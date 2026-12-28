import RationalDensity

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev RationalFourier := List (ℚ × ℤ)

def ratReal (P : RationalFourier) : FourierPoly :=
  P.map fun p => ((p.1:ℝ),(p.2:ℝ))

def ratPair (p q : ℚ × ℤ) : RationalFourier :=
  [(p.1*q.1/2,p.2+q.2),(p.1*q.1/2,p.2-q.2)]

def ratProduct (P Q : RationalFourier) : RationalFourier :=
  P.flatMap (fun p => Q.flatMap (ratPair p))

def ratCT (P : RationalFourier) : ℚ :=
  (P.map fun p => if p.2=0 then p.1 else 0).sum

def ratSeries : ℕ → ℕ → List ℚ → RationalFourier
  | _,_,[] => []
  | stride,n,a::P => (a,(stride*n:ℕ))::ratSeries stride (n+1) P

theorem ratReal_product (P Q : RationalFourier) :
    ratReal (ratProduct P Q)=fourierProduct (ratReal P) (ratReal Q) := by
  simp [ratReal,ratProduct,fourierProduct,List.map_flatMap,List.flatMap_map,
    ratPair,fourierPair]

theorem ratReal_ct (P : RationalFourier) :
    fourierMoment (ratReal P) (fun w=>if w=0 then 1 else 0)=(ratCT P:ℝ) := by
  induction P with
  | nil => simp [fourierMoment,ratReal,ratCT]
  | cons p P ih =>
    rcases p with ⟨a,n⟩
    simp only [ratReal,ratCT,fourierMoment,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    by_cases h : n=0 <;> simp [h]

theorem ratReal_series (stride n : ℕ) (P : List ℚ) :
    ratReal (ratSeries stride n P)=seriesFourier stride n P := by
  induction P generalizing n with
  | nil => rfl
  | cons a P ih =>
    simp [ratSeries,ratReal,seriesFourier]
    exact ih (n+1)

def robustMomentRat : (k : RobustKind) → Mode k → ℚ
  | .edge,j => if j.val=0 then 1 else 0
  | .triangle,j => if j.val=0 then 1 else -1/2
  | .path,j => if j.val=0 then 1 else if j.val=1 then 0 else -1/3

theorem robustMomentRat_real (k : RobustKind) (i : Mode k) :
    (robustMomentRat k i:ℝ)=robustMoment k i := by
  cases k <;> simp only [robustMomentRat,robustMoment] <;> split <;>
    (try split) <;> norm_num

def ratPairObs (k l : RobustKind) (q p : ℕ) (i : Mode k) (j : Mode l) : RationalFourier :=
  ratProduct [(1,(i.val*q:ℕ))] [(1,(j.val*p:ℕ))]

theorem ratPairObs_eval (k l : RobustKind) (q p : ℕ) (i : Mode k) (j : Mode l) (t : ℝ) :
    fourierEval (ratReal (ratPairObs k l q p i j)) t =
      Real.cos ((i.val:ℝ)*((q:ℝ)*t))*Real.cos ((j.val:ℝ)*((p:ℝ)*t)) := by
  rw [ratPairObs,ratReal_product,fourierEval_product]
  simp [ratReal,fourierEval,mul_assoc]

/-- An explicitly positivity-certified rational trigonometric density
realizes all prescribed joint moments via the previous finite clock lemma. -/
theorem certified_rational_pair (k l : RobustKind) (q p stride N : ℕ)
    (C : List ℚ) (W : List (ℕ×ℚ))
    (hident : chebSeries 0 C=bernsteinPoly N W) (hw : ∀ w∈W,0≤w.2)
    (hmass : ratCT (ratSeries stride 0 C)=1)
    (hco : ∀ i : Mode k,∀ j : Mode l,
      ratCT (ratProduct (ratSeries stride 0 C) (ratPairObs k l q p i j))=
        robustMomentRat k i * robustMomentRat l j) :
    WeightedUAM (robustKind k) (robustKind l) q p := by
  let P := ratReal (ratSeries stride 0 C)
  let Q := fun j : Mode k × Mode l => ratReal (ratPairObs k l q p j.1 j.2)
  let target := fun j : Mode k × Mode l => robustMoment k j.1*robustMoment l j.2
  have hm : fourierMoment P (fun w=>if w=0 then 1 else 0)=1 := by
    rw [ratReal_ct,hmass]
    norm_num
  have hC (j : Mode k × Mode l) : fourierMoment (fourierProduct P (Q j))
      (fun w=>if w=0 then 1 else 0)=fourierMoment P (fun w=>if w=0 then 1 else 0)*target j := by
    rw [hm,one_mul]
    dsimp [P,Q,target]
    rw [←ratReal_product,ratReal_ct,hco,Rat.cast_mul,robustMomentRat_real,robustMomentRat_real]
  obtain ⟨S,hS⟩ := finite_fourier_cover P Q
  obtain ⟨n,L,time,ht,hL⟩ := free_fourier_law P Q target S hS
    (by rw [hm]; norm_num)
    (fun t _=>by dsimp [P]; rw [ratReal_series]; exact rational_density_nonnegative stride N C W hident hw t)
    hC
  refine ⟨n,L,time,ht,?_⟩
  apply (weighted_pair_physical_iff L time _ _ q p).mpr
  apply robust_pair_moment_uniform k l q p L time
  intro i j
  simpa only [Q,target,ratPairObs_eval] using hL (i,j)

/-- Reparametrizing a common positive time by a positive scale preserves UAM. -/
theorem robust_pair_scale (k l : RobustKind) (a b c : ℝ) (hc : 0<c)
    (h : WeightedUAM (robustKind k) (robustKind l) a b) :
    WeightedUAM (robustKind k) (robustKind l) (c*a) (c*b) := by
  obtain ⟨n,L,time,ht,hm⟩ := (weighted_robust_iff_moments k l a b).mp h
  apply (weighted_robust_iff_moments k l (c*a) (c*b)).mpr
  refine ⟨n,L,fun i=>time i/c,fun i=>div_pos (ht i) hc,?_⟩
  intro i j
  have he (v t : ℝ) : c*v*(t/c)=v*t := by field_simp [hc.ne'] <;> ring
  simp_rw [he]
  exact hm i j

end
end ProductResonance
#print axioms ProductResonance.certified_rational_pair
#print axioms ProductResonance.robust_pair_scale
