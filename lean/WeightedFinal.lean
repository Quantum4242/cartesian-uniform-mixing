import ClawNine

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 400000

theorem claw_rational_iff (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ)) :
    WeightedUAM .claw (robustKind l) a b ↔ clawAllowedDen l q := by
  refine ⟨claw_rational_necessary l a b ha p q hq hcop hr,?_⟩
  intro hd
  by_cases he : clawExceptional l q
  · cases l with
    | edge => exact False.elim he
    | triangle =>
      change q=2 ∨ q=3 ∨ q=6 at he
      rcases he with rfl|rfl|rfl
      · exact claw_triangle_q2 a b ha p hcop hr
      · exact claw_triangle_q3 a b ha p hcop hr
      · exact claw_triangle_q6 a b ha p hcop hr
    | path =>
      change q=4 ∨ q=9 ∨ q=12 at he
      rcases he with rfl|rfl|rfl
      · exact claw_path_q4 a b ha p hcop hr
      · exact claw_path_q9 a b ha p hcop hr
      · exact claw_path_q12 a b ha p hcop hr
  · exact claw_rational_regular l a b ha p q hq hcop hr hd he

theorem positive_reduced_or_irrational (x : ℝ) (hx : 0<x) :
    Irrational x ∨ ∃ p q : ℕ,0<p ∧ 0<q ∧ Nat.Coprime p q ∧ x=(p:ℝ)/(q:ℝ) := by
  by_cases hi : Irrational x
  · exact Or.inl hi
  · right
    obtain ⟨r,hr⟩ := exists_rat_of_not_irrational hi
    have hrpos : 0<r := by exact_mod_cast (hr ▸ hx)
    have hnpos := Rat.num_pos.mpr hrpos
    let p := r.num.natAbs
    let q := r.den
    have hp : 0<p := by dsimp [p]; omega
    refine ⟨p,q,hp,r.pos,r.reduced,?_⟩
    rw [hr,Rat.cast_def]
    have hn : (p:ℤ)=r.num := Int.natAbs_of_nonneg hnpos.le
    exact congrArg (fun z : ℤ => (z:ℝ)/(q:ℝ)) hn.symm

def mixedScale (k : ElementaryKind) : ℝ := if k=.claw then 3 else 1

def mixedAllowedDen (k : ElementaryKind) (l : RobustKind) (q : ℕ) : Prop :=
  if k=.claw then clawAllowedDen l q else densityDegree l+momentDegree l<q

def mixedCriterion (k : ElementaryKind) (l : RobustKind) (a b : ℝ) : Prop :=
  Irrational (b/(mixedScale k*a)) ∨
  ∃ p q : ℕ,0<p ∧ 0<q ∧ Nat.Coprime p q ∧
    b/(mixedScale k*a)=(p:ℝ)/(q:ℝ) ∧ mixedAllowedDen k l q

theorem mixedScale_pos (k : ElementaryKind) : 0<mixedScale k := by
  cases k <;> norm_num [mixedScale]

theorem mixed_rational_iff (k : ElementaryKind) (hk : Boundary k) (l : RobustKind)
    (a b : ℝ) (ha : 0<a) (p q : ℕ) (hq : 0<q) (hc : Nat.Coprime p q)
    (hr : b/(mixedScale k*a)=(p:ℝ)/(q:ℝ)) :
    WeightedUAM k (robustKind l) a b ↔ mixedAllowedDen k l q := by
  cases k with
  | edge | triangle | path => simp [Boundary] at hk
  | completeFour | square =>
    simpa [mixedScale,mixedAllowedDen] using
      orderTwo_rational_iff _ hk rfl l a b ha p q hq hc (by simpa [mixedScale] using hr)
  | claw =>
    simpa [mixedScale,mixedAllowedDen] using
      claw_rational_iff l a b ha p q hq hc (by simpa [mixedScale] using hr)

theorem mixed_irrational (k : ElementaryKind) (hk : Boundary k) (l : RobustKind)
    (a b : ℝ) (ha : 0<a) (hi : Irrational (b/(mixedScale k*a))) :
    WeightedUAM k (robustKind l) a b := by
  cases k with
  | edge | triangle | path => simp [Boundary] at hk
  | completeFour | square =>
    exact boundary_robust_irrational _ hk l a b ha (by simpa [mixedScale] using hi)
  | claw =>
    apply boundary_robust_no_short_alias .claw hk l a b ha
    intro v _ hv z hz
    simp [mixedScale] at hi
    apply hi.ne_rational z (3*v)
    have hv0 : (v:ℝ)≠0 := by exact_mod_cast hv
    field_simp [ha.ne',hv0] at hz ⊢
    push_cast
    linarith

theorem mixed_pair_iff (k : ElementaryKind) (hk : Boundary k) (l : RobustKind)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    WeightedUAM k (robustKind l) a b ↔ mixedCriterion k l a b := by
  constructor
  · intro hu
    rcases positive_reduced_or_irrational (b/(mixedScale k*a))
        (div_pos hb (mul_pos (mixedScale_pos k) ha)) with hi|⟨p,q,hp,hq,hc,hr⟩
    · exact Or.inl hi
    · exact Or.inr ⟨p,q,hp,hq,hc,hr,(mixed_rational_iff k hk l a b ha p q hq hc hr).mp hu⟩
  · rintro (hi|⟨p,q,_,hq,hc,hr,hd⟩)
    · exact mixed_irrational k hk l a b ha hi
    · exact (mixed_rational_iff k hk l a b ha p q hq hc hr).mpr hd

def boundaryCriterion (k l : ElementaryKind) (a b : ℝ) : Prop :=
  ∃ p q : ℕ,0<p ∧ 0<q ∧ Nat.Coprime p q ∧
    b*(clockDenom l:ℝ)/(a*(clockDenom k:ℝ))=(p:ℝ)/(q:ℝ) ∧
    ¬clockDenom l∣p ∧ ¬clockDenom k∣q

theorem boundary_pair_iff_reduced (k l : ElementaryKind) (hk : Boundary k) (hl : Boundary l)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    WeightedUAM k l a b ↔ boundaryCriterion k l a b := by
  have hpK : (0:ℝ)<clockDenom k := by exact_mod_cast clockDenom_pos k
  have hpL : (0:ℝ)<clockDenom l := by exact_mod_cast clockDenom_pos l
  constructor
  · intro hu
    rcases positive_reduced_or_irrational (b*(clockDenom l:ℝ)/(a*(clockDenom k:ℝ)))
        (by positivity) with hi|⟨p,q,hp,hq,hc,hr⟩
    · obtain ⟨p,q,hp,hq,_,_,he⟩ := (boundary_ratio_iff k l hk hl a b ha hb).mp hu
      exfalso
      apply hi.ne_rational (p:ℤ) (q:ℤ)
      push_cast
      exact he
    · exact ⟨p,q,hp,hq,hc,hr,(boundary_reduced_ratio k l hk hl a b ha hb p q hp hq hc hr).mp hu⟩
  · rintro ⟨p,q,hp,hq,hc,hr,hd⟩
    exact (boundary_reduced_ratio k l hk hl a b ha hb p q hp hq hc hr).mpr hd

def robustTag : ElementaryKind → Option RobustKind
  | .edge => some .edge
  | .triangle => some .triangle
  | .path => some .path
  | _ => none

theorem robustTag_some (k : ElementaryKind) (l : RobustKind) (h : robustTag k=some l) :
    k=robustKind l := by cases k <;> cases l <;> simp [robustTag,robustKind] at h ⊢

theorem robustTag_none (k : ElementaryKind) (h : robustTag k=none) : Boundary k := by
  cases k <;> simp [robustTag,Boundary] at h ⊢

def weightedCriterion (k l : ElementaryKind) (a b : ℝ) : Prop :=
  match robustTag k,robustTag l with
  | some r,some s => robustAllowed r s a b
  | none,some s => mixedCriterion k s a b
  | some r,none => mixedCriterion l r b a
  | none,none => boundaryCriterion k l a b

/-- Complete classification for every pair of the six elementary graph
kinds and every pair of positive weights (expressed as natural rates). -/
theorem weighted_elementary_pair_iff (k l : ElementaryKind) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) : WeightedUAM k l a b ↔ weightedCriterion k l a b := by
  cases hk : robustTag k with
  | none =>
    cases hl : robustTag l with
    | none =>
      simpa [weightedCriterion,hk,hl] using boundary_pair_iff_reduced k l
        (robustTag_none k hk) (robustTag_none l hl) a b ha hb
    | some s =>
      simp only [weightedCriterion,hk,hl]
      rw [robustTag_some l s hl]
      exact mixed_pair_iff k (robustTag_none k hk) s a b ha hb
  | some r =>
    cases hl : robustTag l with
    | none =>
      simp only [weightedCriterion,hk,hl]
      rw [robustTag_some k r hk,weightedUAM_swap]
      exact mixed_pair_iff l (robustTag_none l hl) r b a hb ha
    | some s =>
      simp only [weightedCriterion,hk,hl]
      rw [robustTag_some k r hk,robustTag_some l s hl]
      exact robust_pair_iff r s a b ha hb

end
end ProductResonance
#print axioms ProductResonance.claw_rational_iff
#print axioms ProductResonance.mixed_pair_iff
#print axioms ProductResonance.boundary_pair_iff_reduced
#print axioms ProductResonance.weighted_elementary_pair_iff
