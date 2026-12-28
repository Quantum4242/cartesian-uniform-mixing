import ElementaryProduct
import TensorEvolution

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {e tr p q r s : ℕ}

/-- The actual Cartesian sum Hamiltonian on the full finite product.
The conclusion is the forbidden-count criterion, not a moment assumption. -/
theorem elementary_cartesian_necessary (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (fun k x y => Complex.normSq (physicalEvolution
      (piHamiltonian (factorAdj (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s))) (time k) x y))) :
    p ≤ 1 ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 2 ≤ tr) ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 1 ≤ s) ∧
    ¬ (2 ≤ tr ∧ 1 ≤ s) := by
  apply elementary_physical_tensor_necessary L time
  intro x y
  have he := h x y
  simp_rw [physicalProbability_pi] at he
  exact he

end
end ProductResonance
#print axioms ProductResonance.elementary_cartesian_necessary
