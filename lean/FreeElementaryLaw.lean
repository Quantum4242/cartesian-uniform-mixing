import LatticeFourier

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1200000

abbrev MomentIndex := Fin 2 × Fin 2 × Fin 3

def density12 : LatticePoly (ℤ × ℤ) :=
  latticeProduct [(1,(0,0)),(-1,(3,0))] [(1,(0,0)),(-2/3,(0,2))]

def observable12 (j : MomentIndex) : LatticePoly (ℤ × ℤ) :=
  latticeProduct (latticeProduct [(1,(2*(j.1.val:ℤ),0))]
    [(1,(3*(j.2.1.val:ℤ),0))]) [(1,(0,(j.2.2.val:ℤ)))]

def target12 (j : MomentIndex) : ℝ :=
  (if j.1.val=0 then 1 else 0) *
    (if j.2.1.val=0 then 1 else -1/2) *
    (if j.2.2.val=0 then 1 else if j.2.2.val=1 then 0 else -1/3)

theorem density12_ct : latticeMoment density12 (fun v => if v=0 then 1 else 0) = 1 := by
  norm_num [density12,latticeProduct,latticePair,latticeMoment,Prod.ext_iff]

theorem density12_nonnegative (t : ℝ) : 0 ≤ fourierEval (latticeReal freq12 density12) t := by
  rw [density12,latticeReal_product,fourierEval_product]
  have h1 : fourierEval (latticeReal freq12 [(1,(0,0)),(-1,(3,0))]) t =
      1-Real.cos (3*t) := by simp [latticeReal,fourierEval,freq12]; ring
  have h2 : fourierEval (latticeReal freq12 [(1,(0,0)),(-2/3,(0,2))]) t =
      1-2/3*Real.cos (2*Real.sqrt 2*t) := by simp [latticeReal,fourierEval,freq12]; ring
  rw [h1,h2]
  exact mul_nonneg (by linarith [Real.cos_le_one (3*t)])
    (by linarith [Real.cos_le_one (2*Real.sqrt 2*t)])

theorem observable12_eval (j : MomentIndex) (t : ℝ) :
    fourierEval (latticeReal freq12 (observable12 j)) t =
      Real.cos (2*(j.1.val:ℝ)*t)*Real.cos (3*(j.2.1.val:ℝ)*t)*
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*t) := by
  rw [observable12,latticeReal_product,latticeReal_product,
    fourierEval_product,fourierEval_product]
  simp [fourierEval,latticeReal,freq12]

theorem density12_moments : ∀ j : MomentIndex,
    latticeMoment (latticeProduct density12 (observable12 j)) (fun v => if v=0 then 1 else 0) =
      target12 j := by
  rintro ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [density12,observable12,latticeProduct,latticePair,latticeMoment,
      target12,Prod.ext_iff]

/-- Exact joint moment law for one edge, one triangle and one three-vertex path,
at their ordinary graph frequencies. No arithmetic approximation of time. -/
theorem free_elementary_moments :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ),
      (∀ i,0<time i) ∧ ∀ j : MomentIndex,
      L.avg (fun i => Real.cos (2*(j.1.val:ℝ)*time i) *
        Real.cos (3*(j.2.1.val:ℝ)*time i) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*time i)) = target12 j := by
  let P := latticeReal freq12 density12
  let Q := fun j => latticeReal freq12 (observable12 j)
  obtain ⟨S,hS⟩ := finite_fourier_cover P Q
  have hm : fourierMoment P (fun w => if w=0 then 1 else 0)=1 := by
    dsimp [P]; rw [lattice_ct_freq12,density12_ct]
  have hc (j : MomentIndex) : fourierMoment (fourierProduct P (Q j)) (fun w => if w=0 then 1 else 0) =
      fourierMoment P (fun w => if w=0 then 1 else 0)*target12 j := by
    rw [hm,one_mul]; dsimp [P,Q]; rw [← latticeReal_product,lattice_ct_freq12,density12_moments]
  obtain ⟨n,L,time,ht,hL⟩ := free_fourier_law P Q target12 S hS
    (by rw [hm]; norm_num) (fun t _ => density12_nonnegative t) hc
  refine ⟨n,L,time,ht,?_⟩
  intro j
  simpa only [Q,observable12_eval] using hL j

end
end ProductResonance
#print axioms ProductResonance.density12_ct
#print axioms ProductResonance.density12_moments
#print axioms ProductResonance.free_elementary_moments
