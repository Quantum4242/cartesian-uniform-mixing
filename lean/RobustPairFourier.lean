import RobustPairMoments
import LatticeFourier

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1800000

def densityDegree : RobustKind → ℕ
  | .edge => 0
  | .triangle => 1
  | .path => 2

def density1D : RobustKind → LatticePoly ℤ
  | .edge => [(1,0)]
  | .triangle => [(1,0),(-1,1)]
  | .path => [(1,0),(-2/3,2)]

def axisX (P : LatticePoly ℤ) : LatticePoly (ℤ × ℤ) :=
  P.map fun p => (p.1,(p.2,0))
def axisY (P : LatticePoly ℤ) : LatticePoly (ℤ × ℤ) :=
  P.map fun p => (p.1,(0,p.2))

def pairDensity (k l : RobustKind) : LatticePoly (ℤ × ℤ) :=
  latticeProduct (axisX (density1D k)) (axisY (density1D l))

def pairObservable (k l : RobustKind) (i : Mode k) (j : Mode l) : LatticePoly (ℤ × ℤ) :=
  latticeProduct [(1,((i.val:ℤ),0))] [(1,(0,(j.val:ℤ)))]

def freqAB (a b : ℝ) : (ℤ × ℤ) →+ ℝ where
  toFun x := (x.1:ℝ)*a+(x.2:ℝ)*b
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem freqAB_irr_zero (a b : ℝ) (ha : a≠0) (hi : Irrational (b/a)) (v : ℤ×ℤ)
    (h : freqAB a b v=0) : v=0 := by
  change ((v.1:ℝ)*a+(v.2:ℝ)*b)=0 at h
  by_cases hv : v.2=0
  · rw [hv] at h
    push_cast at h
    have he : (v.1:ℝ)=0 := (mul_eq_zero.mp (by linarith : (v.1:ℝ)*a=0)).resolve_right ha
    exact Prod.ext (by exact_mod_cast he) hv
  · exfalso
    apply hi.ne_rational (-v.1) v.2
    have hv0 : (v.2:ℝ)≠0 := by exact_mod_cast hv
    field_simp [ha,hv0]
    push_cast
    linarith

theorem density_axisX_nonnegative (k : RobustKind) (a b t : ℝ) :
    0≤fourierEval (latticeReal (freqAB a b) (axisX (density1D k))) t := by
  cases k
  · norm_num [fourierEval,latticeReal,freqAB,axisX,density1D]
  · simp [fourierEval,latticeReal,freqAB,axisX,density1D]
    linarith [Real.cos_le_one (a*t)]
  · simp [fourierEval,latticeReal,freqAB,axisX,density1D]
    linarith [Real.cos_le_one (2*a*t)]

theorem density_axisY_nonnegative (k : RobustKind) (a b t : ℝ) :
    0≤fourierEval (latticeReal (freqAB a b) (axisY (density1D k))) t := by
  cases k
  · norm_num [fourierEval,latticeReal,freqAB,axisY,density1D]
  · simp [fourierEval,latticeReal,freqAB,axisY,density1D]
    linarith [Real.cos_le_one (b*t)]
  · simp [fourierEval,latticeReal,freqAB,axisY,density1D]
    linarith [Real.cos_le_one (2*b*t)]

theorem pairDensity_nonnegative (k l : RobustKind) (a b t : ℝ) :
    0≤fourierEval (latticeReal (freqAB a b) (pairDensity k l)) t := by
  rw [pairDensity,latticeReal_product,fourierEval_product]
  exact mul_nonneg (density_axisX_nonnegative k a b t) (density_axisY_nonnegative l a b t)

theorem pairObservable_eval (k l : RobustKind) (i : Mode k) (j : Mode l) (a b t : ℝ) :
    fourierEval (latticeReal (freqAB a b) (pairObservable k l i j)) t =
      Real.cos ((i.val:ℝ)*(a*t))*Real.cos ((j.val:ℝ)*(b*t)) := by
  rw [pairObservable,latticeReal_product,fourierEval_product]
  simp [fourierEval,latticeReal,freqAB,mul_assoc]

theorem pairDensity_ct (k l : RobustKind) :
    latticeMoment (pairDensity k l) (fun v => if v=0 then 1 else 0) = 1 := by
  cases k <;> cases l <;> norm_num [pairDensity,axisX,axisY,density1D,latticeProduct,latticePair,latticeMoment,Prod.ext_iff]

theorem pairDensity_moments (k l : RobustKind) (i : Mode k) (j : Mode l) :
    latticeMoment (latticeProduct (pairDensity k l) (pairObservable k l i j))
      (fun v => if v=0 then 1 else 0) = robustMoment k i*robustMoment l j := by
  cases k <;> cases l <;> fin_cases i <;> fin_cases j <;>
    norm_num [pairDensity,pairObservable,axisX,axisY,density1D,
      latticeProduct,latticePair,latticeMoment,robustMoment,Prod.ext_iff]

def FrequencyBox (P : LatticePoly (ℤ×ℤ)) (A B : ℤ) : Prop :=
  ∀ p∈P, |p.2.1|≤A ∧ |p.2.2|≤B

theorem latticeProduct_box (P Q : LatticePoly (ℤ×ℤ)) (A B C D : ℤ)
    (hP : FrequencyBox P A B) (hQ : FrequencyBox Q C D) :
    FrequencyBox (latticeProduct P Q) (A+C) (B+D) := by
  intro p hp
  obtain ⟨x,hx,hpx⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,hyx⟩ := List.mem_flatMap.mp hpx
  obtain ⟨h1,h2⟩ := hP x hx
  obtain ⟨h3,h4⟩ := hQ y hy
  simp only [latticePair,List.mem_cons,List.not_mem_nil,or_false] at hyx
  rcases hyx with rfl|rfl
  · exact ⟨(abs_add_le _ _).trans (add_le_add h1 h3),
      (abs_add_le _ _).trans (add_le_add h2 h4)⟩
  · exact ⟨(abs_sub _ _).trans (add_le_add h1 h3),
      (abs_sub _ _).trans (add_le_add h2 h4)⟩

theorem pairDensity_box (k l : RobustKind) :
    FrequencyBox (pairDensity k l) (densityDegree k) (densityDegree l) := by
  have hX (r : RobustKind) : FrequencyBox (axisX (density1D r)) (densityDegree r) 0 := by
    cases r <;> intro p hp <;> simp [axisX,density1D] at hp <;>
      rcases hp with rfl|rfl <;> norm_num [densityDegree]
  have hY (r : RobustKind) : FrequencyBox (axisY (density1D r)) 0 (densityDegree r) := by
    cases r <;> intro p hp <;> simp [axisY,density1D] at hp <;>
      rcases hp with rfl|rfl <;> norm_num [densityDegree]
  simpa [pairDensity] using latticeProduct_box _ _ _ _ _ _ (hX k) (hY l)


theorem pairObservable_box (k l : RobustKind) (i : Mode k) (j : Mode l) :
    FrequencyBox (pairObservable k l i j) (momentDegree k) (momentDegree l) := by
  have hi : (i.val:ℤ)≤(momentDegree k:ℤ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have hj : (j.val:ℤ)≤(momentDegree l:ℤ) := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hX : FrequencyBox [(1,((i.val:ℤ),0))] (momentDegree k) 0 := by
    intro p hp
    simp at hp
    subst p
    simpa using hi
  have hY : FrequencyBox [(1,(0,(j.val:ℤ)))] 0 (momentDegree l) := by
    intro p hp
    simp at hp
    subst p
    simpa using hj
  simpa [pairObservable] using latticeProduct_box _ _ _ _ _ _ hX hY

/-- Nonresonance in a finite, explicitly bounded Fourier rectangle suffices
for exact weighted two-factor uniformity. -/
theorem robust_pair_no_short_relation (k l : RobustKind) (a b : ℝ)
    (hnr : ∀ v : ℤ×ℤ, |v.1|≤(densityDegree k:ℤ)+momentDegree k →
      |v.2|≤(densityDegree l:ℤ)+momentDegree l →
      freqAB a b v=0 → v=0) :
    WeightedUAM (robustKind k) (robustKind l) a b := by
  let P := latticeReal (freqAB a b) (pairDensity k l)
  let Q := fun j : Mode k × Mode l => latticeReal (freqAB a b) (pairObservable k l j.1 j.2)
  let target := fun j : Mode k × Mode l => robustMoment k j.1*robustMoment l j.2
  let m := fun w : ℝ => if w=0 then (1:ℝ) else 0
  have he (R : LatticePoly (ℤ×ℤ))
      (hR : FrequencyBox R ((densityDegree k:ℤ)+momentDegree k)
          ((densityDegree l:ℤ)+momentDegree l)) :
      fourierMoment (latticeReal (freqAB a b) R) m =
      latticeMoment R (fun v=>if v=0 then 1 else 0) := by
    rw [latticeReal_moment]
    unfold latticeMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have H := hR v hv
    have hh : freqAB a b v.2=0 ↔ v.2=0 :=
      ⟨hnr v.2 H.1 H.2,fun hh=>by rw [hh,map_zero]⟩
    simp [m,Function.comp_def,hh]
  have hm : fourierMoment P m=1 := by
    dsimp [P]
    rw [he _ (fun v hv => ⟨(pairDensity_box k l v hv).1.trans (le_add_of_nonneg_right (by positivity)),
      (pairDensity_box k l v hv).2.trans (le_add_of_nonneg_right (by positivity))⟩),pairDensity_ct]
  have hc (j : Mode k × Mode l) : fourierMoment (fourierProduct P (Q j)) m =
      fourierMoment P m*target j := by
    rw [hm,one_mul]
    dsimp [P,Q,target]
    rw [← latticeReal_product,he _ (latticeProduct_box _ _ _ _ _ _
      (pairDensity_box k l) (pairObservable_box k l j.1 j.2)),pairDensity_moments]
  obtain ⟨S,hS⟩ := finite_fourier_cover P Q
  obtain ⟨n,L,time,ht,hL⟩ := free_fourier_law P Q target S hS
    (by change 0<fourierMoment P m; rw [hm]; norm_num)
    (fun t _ => pairDensity_nonnegative k l a b t) hc
  refine ⟨n,L,time,ht,?_⟩
  apply (weighted_pair_physical_iff L time _ _ a b).mpr
  apply robust_pair_moment_uniform k l a b L time
  intro i j
  simpa only [Q,target,pairObservable_eval] using hL (i,j)

theorem robust_pair_irrational (k l : RobustKind) (a b : ℝ) (ha : a≠0)
    (hi : Irrational (b/a)) : WeightedUAM (robustKind k) (robustKind l) a b :=
  robust_pair_no_short_relation k l a b (fun v _ _ => freqAB_irr_zero a b ha hi v)

end
end ProductResonance
#print axioms ProductResonance.robust_pair_no_short_relation
#print axioms ProductResonance.robust_pair_irrational
