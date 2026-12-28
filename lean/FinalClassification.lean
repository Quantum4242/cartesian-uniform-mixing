import NormalizedProduct

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1800000

theorem edge_cos_of_clock (t : ℝ) (h : Real.cos (4*t)=-1) : Real.cos (2*t)=0 := by
  rw [show 4*t=2*(2*t) by ring,Real.cos_two_mul] at h
  nlinarith

theorem complete_two_instant (x y : Fin 2) : 2*completeReadout 2 0 x y=1 := by
  by_cases h : x=y <;> norm_num [completeReadout,h]
theorem complete_three_instant (x y : Fin 3) : 3*completeReadout 3 (-1/2) x y=1 := by
  by_cases h : x=y <;> norm_num [completeReadout,h]
theorem complete_four_instant (x y : Fin 4) : 4*completeReadout 4 (-1) x y=1 := by
  by_cases h : x=y <;> norm_num [completeReadout,h]
theorem square_instant (x y : Fin 2 ⊕ Fin 2) : 4*bipartiteReadout 2 2 0 x y=1 := by
  cases x <;> cases y <;> simp [bipartiteReadout] <;> (try split) <;> norm_num
theorem claw_instant (x y : Fin 1 ⊕ Fin 3) : 4*bipartiteReadout 1 3 (-1/2) x y=1 := by
  cases x <;> cases y <;> simp [bipartiteReadout] <;> (try split) <;> norm_num
  all_goals try (rename_i h; exact h (Subsingleton.elim _ _))

variable {ι : Type*} [Fintype ι]
variable {e tr p q r s : ℕ}

/-- A common-time law for the elementary triple plus the required exact
clocks extends to arbitrary compatible multiplicities. -/
theorem elementary_count_extension (L : Law ι) (time : ι → ℝ)
    (hp : p≤1)
    (hu : Uniform L (elementaryTriple time))
    (ha : (1≤q+r ∨ 2≤e) → ∀ i, Real.cos (4*time i)=-1)
    (hb : (2≤tr) → ∀ i, Real.cos (3*time i)=-1/2)
    (hc : (1≤s) → ∀ i, Real.cos (Real.sqrt 3*time i)=-1/2) :
    Uniform L (piReadout (factorReadout (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s) time)) := by
  classical
  let A := 1≤q+r ∨ 2≤e
  let B := 2≤tr
  let E := fun i => completeReadout 2 (Real.cos (2*time i))
  let T := fun i => completeReadout 3 (Real.cos (3*time i))
  let P := fun i => bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time i))
  let Q := fun i => completeReadout 4 (Real.cos (4*time i))
  let R := fun i => bipartiteReadout 2 2 (Real.cos (2*time i))
  let S := fun i => bipartiteReadout 1 3 (Real.cos (Real.sqrt 3*time i))
  apply normalized_pi_uniform
  intro x y
  let xe (j : Fin e) : Fin 2 := x (.inl j)
  let ye (j : Fin e) : Fin 2 := y (.inl j)
  let xt (j : Fin tr) : Fin 3 := x (.inr (.inl j))
  let yt (j : Fin tr) : Fin 3 := y (.inr (.inl j))
  let xp (j : Fin p) : Fin 1 ⊕ Fin 2 := x (.inr (.inr (.inl j)))
  let yp (j : Fin p) : Fin 1 ⊕ Fin 2 := y (.inr (.inr (.inl j)))
  let xq (j : Fin q) : Fin 4 := x (.inr (.inr (.inr (.inl j))))
  let yq (j : Fin q) : Fin 4 := y (.inr (.inr (.inr (.inl j))))
  let xr (j : Fin r) : Fin 2 ⊕ Fin 2 := x (.inr (.inr (.inr (.inr (.inl j)))))
  let yr (j : Fin r) : Fin 2 ⊕ Fin 2 := y (.inr (.inr (.inr (.inr (.inl j)))))
  let xs (j : Fin s) : Fin 1 ⊕ Fin 3 := x (.inr (.inr (.inr (.inr (.inr j)))))
  let ys (j : Fin s) : Fin 1 ⊕ Fin 3 := y (.inr (.inr (.inr (.inr (.inr j)))))
  have he (i : ι) : (∏ j, scaledReadout E i (xe j) (ye j)) =
    if 0<e ∧ ¬A then scaledReadout E i (pickFirst xe) (pickFirst ye) else 1 := by
    apply collapse_fin e _ _ _ A
    · intro h j
      change (Fintype.card (Fin 2):ℝ)*completeReadout 2 (Real.cos (2*time i)) _ _=1
      rw [edge_cos_of_clock _ (ha h i)]
      simpa using complete_two_instant (xe j) (ye j)
    · dsimp [A]; omega
  have ht (i : ι) : (∏ j, scaledReadout T i (xt j) (yt j)) =
    if 0<tr ∧ ¬B then scaledReadout T i (pickFirst xt) (pickFirst yt) else 1 := by
    apply collapse_fin tr _ _ _ B
    · intro h j
      change (Fintype.card (Fin 3):ℝ)*completeReadout 3 (Real.cos (3*time i)) _ _=1
      rw [hb h i]
      simpa using complete_three_instant (xt j) (yt j)
    · dsimp [B]; omega
  have hP (i : ι) : (∏ j, scaledReadout P i (xp j) (yp j)) =
    if 0<p then scaledReadout P i (pickFirst xp) (pickFirst yp) else 1 := by
    simpa using collapse_fin p (scaledReadout P i) xp yp False (fun h => h.elim) (fun _=>hp)
  have hQ (i : ι) : (∏ j, scaledReadout Q i (xq j) (yq j)) =1 := by
    apply Finset.prod_eq_one
    intro j _
    have hj := j.isLt
    have h := ha (Or.inl (by omega)) i
    change (Fintype.card (Fin 4):ℝ)*completeReadout 4 (Real.cos (4*time i)) _ _=1
    rw [h]
    simpa using complete_four_instant (xq j) (yq j)
  have hR (i : ι) : (∏ j, scaledReadout R i (xr j) (yr j)) =1 := by
    apply Finset.prod_eq_one
    intro j _
    have hj := j.isLt
    have h := ha (Or.inl (by omega)) i
    change (Fintype.card (Fin 2 ⊕ Fin 2):ℝ)*bipartiteReadout 2 2 (Real.cos (2*time i)) _ _=1
    rw [edge_cos_of_clock _ h]
    simpa using square_instant (xr j) (yr j)
  have hS (i : ι) : (∏ j, scaledReadout S i (xs j) (ys j))=1 := by
    apply Finset.prod_eq_one
    intro j _
    have hj := j.isLt
    have h := hc (by omega) i
    change (Fintype.card (Fin 1 ⊕ Fin 3):ℝ)*bipartiteReadout 1 3 (Real.cos (Real.sqrt 3*time i)) _ _=1
    rw [h]
    simpa using claw_instant (xs j) (ys j)
  have hpoint (i : ι) :
      (∏ j : FactorIndex e tr p q r s, scaledReadout (factorReadout time j) i (x j) (y j)) =
        (if 0<e ∧ ¬A then scaledReadout E i (pickFirst xe) (pickFirst ye) else 1) *
        (if 0<tr ∧ ¬B then scaledReadout T i (pickFirst xt) (pickFirst yt) else 1) *
        (if 0<p then scaledReadout P i (pickFirst xp) (pickFirst yp) else 1) := by
    simp only [Fintype.prod_sum_type]
    change (∏ j, scaledReadout E i (xe j) (ye j)) *
      ((∏ j, scaledReadout T i (xt j) (yt j)) *
      ((∏ j, scaledReadout P i (xp j) (yp j)) *
      ((∏ j, scaledReadout Q i (xq j) (yq j)) *
      ((∏ j, scaledReadout R i (xr j) (yr j)) *
      (∏ j, scaledReadout S i (xs j) (ys j)))))) = _
    rw [he,ht,hP,hQ,hR,hS]
    ring
  simp_rw [hpoint]
  exact optional_triple_average L E T P (completeReadout_row 2 _) (completeReadout_row 3 _)
    (bipartiteReadout_row 1 2 (by decide) (by decide) _) hu
    (0<e ∧ ¬A) (0<tr ∧ ¬B) (0<p)
    (pickFirst xe,pickFirst xt,pickFirst xp) (pickFirst ye,pickFirst yt,pickFirst yp)

/-- Complete necessary and sufficient count classification for unweighted
Cartesian products of the six feasible basic graphs. -/
theorem elementary_cartesian_iff (e tr p q r s : ℕ) :
    (∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
      Uniform L (fun k x y => Complex.normSq (physicalEvolution
        (piHamiltonian (factorAdj (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s))) (time k) x y))) ↔
    p ≤ 1 ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 2 ≤ tr) ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 1 ≤ s) ∧
    ¬ (2 ≤ tr ∧ 1 ≤ s) := by
  constructor
  · rintro ⟨n,L,time,_,hu⟩
    exact elementary_cartesian_necessary L time hu
  · rintro ⟨hp,hAB,hAC,hBC⟩
    obtain ⟨n,L,time,ht,hu,ha,hb,hc⟩ := compatible_clock_law _ _ _ hAB hAC hBC
    refine ⟨n,L,time,ht,?_⟩
    have he := elementary_count_extension (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s) L time hp hu ha hb hc
    intro x y
    simp_rw [physicalProbability_pi,factor_physical]
    exact he x y

end
end ProductResonance
#print axioms ProductResonance.elementary_count_extension
#print axioms ProductResonance.elementary_cartesian_iff
