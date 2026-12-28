import ProjectorCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open scoped BigOperators Matrix
open Matrix
namespace ProductResonance
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

def tripotentProjectors (D : Matrix n n ℂ) : Fin 3 → Matrix n n ℂ :=
  ![1-D*D, (1/2:ℂ) • (D*D+D), (1/2:ℂ) • (D*D-D)]

theorem tripotent_resolution (D : Matrix n n ℂ) (h : D*D*D=D) :
    CompleteOrthogonalIdempotents (tripotentProjectors D) := by
  have h' : D*(D*D)=D := by rwa [← mul_assoc]
  have h4 : D*D*(D*D)=D*D := by rw [← mul_assoc,h]
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [tripotentProjectors,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,
        mul_smul_comm,smul_smul] <;> module
  · simp [tripotentProjectors,Fin.sum_univ_three]
    module

theorem exp_tripotent (D : Matrix n n ℂ) (h : D*D*D=D) (z : ℂ) :
    NormedSpace.exp (z • D) =
      1 + ((Complex.exp z+Complex.exp (-z))/2-1) • (D*D) +
      ((Complex.exp z-Complex.exp (-z))/2) • D := by
  let f : Fin 3 → ℂ := ![0,z,-z]
  have hf : z • D = ∑ i, f i • tripotentProjectors D i := by
    simp [f,tripotentProjectors,Fin.sum_univ_three]
    module
  rw [hf, exp_resolution _ (tripotent_resolution D h) f]
  simp [f,tripotentProjectors,Fin.sum_univ_three]
  module

end
end ProductResonance
#print axioms ProductResonance.exp_tripotent
