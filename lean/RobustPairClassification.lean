import RobustExceptions
import RobustObstructions

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 2000000

theorem weightedUAM_swap_forward (k l : ElementaryKind) (a b : ℝ)
    (h : WeightedUAM k l a b) : WeightedUAM l k b a := by
  obtain ⟨n,L,time,ht,hu⟩ := h
  refine ⟨n,L,time,ht,(weighted_pair_physical_iff L time l k b a).mpr ?_⟩
  have he := (weighted_pair_physical_iff L time k l a b).mp hu
  intro x y
  have hxy := he (x.2,x.1) (y.2,y.1)
  simpa [productReadout,Fintype.card_prod,mul_comm] using hxy

theorem weightedUAM_swap (k l : ElementaryKind) (a b : ℝ) :
    WeightedUAM k l a b ↔ WeightedUAM l k b a :=
  ⟨weightedUAM_swap_forward k l a b,weightedUAM_swap_forward l k b a⟩

theorem phase_pair_instant (k l : ElementaryKind) (a b t : ℝ) (ht : 0<t)
    (hk : ∀ x y,phaseReadout k (a*t) x y=1/(Fintype.card (kindVertex k):ℝ))
    (hl : ∀ x y,phaseReadout l (b*t) x y=1/(Fintype.card (kindVertex l):ℝ)) :
    WeightedUAM k l a b := by
  let L : Law (Fin 1) := ⟨fun _=>1,fun _=>by norm_num,by simp⟩
  refine ⟨1,L,fun _=>t,fun _=>ht,(weighted_pair_physical_iff L _ k l a b).mpr ?_⟩
  intro x y
  simp only [productReadout,hk,hl,L.avg_const,Fintype.card_prod,Nat.cast_mul]
  ring

theorem edge_edge_one : WeightedUAM .edge .edge 1 1 := by
  apply phase_pair_instant .edge .edge 1 1 (Real.pi/2) (by positivity)
  all_goals intro x y
            change completeReadout 2 (Real.cos (1*(Real.pi/2))) x y=1/2
            rw [one_mul,Real.cos_pi_div_two]
            linarith [complete_two_instant x y]

theorem triangle_triangle_one : WeightedUAM .triangle .triangle 1 1 := by
  apply phase_pair_instant .triangle .triangle 1 1 (2*Real.pi/3) (by positivity)
  all_goals intro x y
            change completeReadout 3 (Real.cos (1*(2*Real.pi/3))) x y=1/3
            rw [one_mul,cos_two_pi_over_three]
            linarith [complete_three_instant x y]

theorem triangle_triangle_two : WeightedUAM .triangle .triangle 1 2 := by
  apply phase_pair_instant .triangle .triangle 1 2 (2*Real.pi/3) (by positivity)
  · intro x y
    change completeReadout 3 (Real.cos (1*(2*Real.pi/3))) x y=1/3
    rw [one_mul,cos_two_pi_over_three]
    linarith [complete_three_instant x y]
  · intro x y
    change completeReadout 3 (Real.cos (2*(2*Real.pi/3))) x y=1/3
    rw [Real.cos_two_mul,cos_two_pi_over_three]
    norm_num
    linarith [complete_three_instant x y]

def robustAllowed (k l : RobustKind) (a b : ℝ) : Prop :=
  match k,l with
  | .edge,.edge | .triangle,.triangle => True
  | .edge,.triangle => b≠a
  | .triangle,.edge => a≠b
  | .path,.edge | .path,.triangle => b≠a ∧ b≠2*a
  | .edge,.path | .triangle,.path => a≠b ∧ a≠2*b
  | .path,.path => b≠a ∧ b≠2*a ∧ a≠2*b

theorem robustAllowed_necessary (k l : RobustKind) (a b : ℝ)
    (h : WeightedUAM (robustKind k) (robustKind l) a b) : robustAllowed k l a b := by
  cases k <;> cases l <;> simp only [robustAllowed,robustKind] at h ⊢
  · intro he; subst b; exact edge_triangle_same_no a h
  · refine ⟨?_,?_⟩
    · intro he; subst a; exact path_edge_same_no b (weightedUAM_swap_forward _ _ _ _ h)
    · intro he; subst a; exact path_edge_double_no b (weightedUAM_swap_forward _ _ _ _ h)
  · intro he; subst a; exact edge_triangle_same_no b (weightedUAM_swap_forward _ _ _ _ h)
  · refine ⟨?_,?_⟩
    · intro he; subst a; exact path_triangle_same_no b (weightedUAM_swap_forward _ _ _ _ h)
    · intro he; subst a; exact path_triangle_double_no b (weightedUAM_swap_forward _ _ _ _ h)
  · refine ⟨?_,?_⟩
    · intro he; subst b; exact path_edge_same_no a h
    · intro he; subst b; exact path_edge_double_no a h
  · refine ⟨?_,?_⟩
    · intro he; subst b; exact path_triangle_same_no a h
    · intro he; subst b; exact path_triangle_double_no a h
  · refine ⟨?_,?_,?_⟩
    · intro he; subst b; exact path_path_same_no a h
    · intro he; subst b; exact path_path_double_no a h
    · intro he; subst a; exact path_path_double_no b (weightedUAM_swap_forward _ _ _ _ h)

/-- Store the certified physical results separately from finite arithmetic dispatch. -/
structure PairCase where
  k : RobustKind
  l : RobustKind
  q : ℕ
  p : ℕ
  proof : WeightedUAM (robustKind k) (robustKind l) q p

def PairCase.key (z : PairCase) := (z.k,z.l,z.q,z.p)

def PairCase.swap (z : PairCase) : PairCase :=
  ⟨z.l,z.k,z.p,z.q,weightedUAM_swap_forward _ _ _ _ z.proof⟩

def pairBase : List PairCase :=
  [⟨.edge,.edge,1,1,edge_edge_one⟩,
   ⟨.triangle,.triangle,1,1,triangle_triangle_one⟩,
   ⟨.triangle,.triangle,1,2,triangle_triangle_two⟩,
   ⟨.path,.path,1,3,cert_pp_3_1⟩,
   ⟨.path,.path,2,3,cert_pp_3_2⟩,
   ⟨.path,.path,1,4,cert_pp_4_1⟩,
   ⟨.path,.path,3,4,cert_pp_4_3⟩,
   ⟨.path,.edge,1,3,cert_pe_3_1⟩,
   ⟨.path,.edge,1,4,cert_pe_4_1⟩,
   ⟨.path,.triangle,1,3,cert_pt_3_1⟩,
   ⟨.path,.triangle,1,4,cert_pt_4_1⟩,
   ⟨.path,.triangle,2,1,cert_pt_1_2⟩,
   ⟨.path,.triangle,2,3,cert_pt_3_2⟩,
   ⟨.edge,.triangle,2,1,cert_et_1_2⟩]

def pairTable : List PairCase := pairBase ++ pairBase.map PairCase.swap

theorem small_key (k l : RobustKind) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hcop : Nat.Coprime p q)
    (hp' : p≤densityDegree k+momentDegree k) (hq' : q≤densityDegree l+momentDegree l)
    (ha : robustAllowed k l q p) :
    (k,l,q,p) ∈ pairTable.map PairCase.key := by
  cases k <;> cases l <;> simp [densityDegree,momentDegree] at hp' hq'
  all_goals interval_cases p <;> interval_cases q <;>
    norm_num [robustAllowed] at ha <;> norm_num [Nat.Coprime] at hcop
  all_goals decide +kernel

/-- Exactly the small rational resonance rectangle is considered here.
All certificates in RobustExceptions are analytic nonnegative polynomials;
there is no graph-size enumeration. -/
theorem robust_pair_small (k l : RobustKind) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hcop : Nat.Coprime p q)
    (hp' : p≤densityDegree k+momentDegree k) (hq' : q≤densityDegree l+momentDegree l)
    (ha : robustAllowed k l q p) :
    WeightedUAM (robustKind k) (robustKind l) q p := by
  obtain ⟨⟨k',l',q',p',proof⟩,_,he⟩ := List.mem_map.mp (small_key k l p q hp hq hcop hp' hq' ha)
  simp only [PairCase.key,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  exact proof

theorem robust_pair_integer (k l : RobustKind) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hcop : Nat.Coprime p q) (ha : robustAllowed k l q p) :
    WeightedUAM (robustKind k) (robustKind l) q p := by
  by_cases h : densityDegree k+momentDegree k<p ∨ densityDegree l+momentDegree l<q
  · exact robust_pair_large_ratio k l q p (by positivity) (by positivity) p q hp hq hcop rfl h
  · exact robust_pair_small k l p q hp hq hcop (by omega) (by omega) ha

theorem robust_allowed_scale (k l : RobustKind) (a b c : ℝ) (hc : 0<c) :
    robustAllowed k l (c*a) (c*b) ↔ robustAllowed k l a b := by
  cases k <;> cases l <;> simp [robustAllowed,hc.ne',
    show ∀ x : ℝ,2*(c*x)=c*(2*x) by intro x; ring]

/-- Complete positive-weight classification of the three robust elementary kinds. -/
theorem robust_pair_iff (k l : RobustKind) (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    WeightedUAM (robustKind k) (robustKind l) a b ↔ robustAllowed k l a b := by
  constructor
  · exact robustAllowed_necessary k l a b
  · intro h
    by_cases hirr : Irrational (b/a)
    · exact robust_pair_irrational k l a b ha.ne' hirr
    · obtain ⟨r,hr⟩ := exists_rat_of_not_irrational hirr
      have hrpos : 0<r := by exact_mod_cast (hr ▸ div_pos hb ha)
      have hnpos := Rat.num_pos.mpr hrpos
      let p := r.num.natAbs
      let q := r.den
      have hp : 0<p := by dsimp [p]; omega
      have hq : 0<q := r.pos
      have hcop : Nat.Coprime p q := r.reduced
      have he : b/a=(p:ℝ)/(q:ℝ) := by
        rw [hr,Rat.cast_def]
        have hn : (p:ℤ)=r.num := Int.natAbs_of_nonneg hnpos.le
        exact congrArg (fun z : ℤ => (z:ℝ)/(q:ℝ)) hn.symm
      let c := a/(q:ℝ)
      have hc : 0<c := by dsimp [c]; positivity
      have he1 : c*(q:ℝ)=a := by dsimp [c]; field_simp
      have he2 : c*(p:ℝ)=b := by
        dsimp [c]
        have hq0 : (q:ℝ)≠0 := by positivity
        field_simp [ha.ne',hq0] at he ⊢
        linarith
      have h' : robustAllowed k l q p := (robust_allowed_scale k l q p c hc).mp (by rwa [he1,he2])
      have hu := robust_pair_scale k l q p c hc (robust_pair_integer k l p q hp hq hcop h')
      rwa [he1,he2] at hu

end
end ProductResonance
#print axioms ProductResonance.robustAllowed_necessary
#print axioms ProductResonance.robust_pair_small
#print axioms ProductResonance.robust_pair_iff
