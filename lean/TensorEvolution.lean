import FactorMarginals
import PhysicalProduct

open scoped BigOperators Matrix Matrix.Norms.Operator
namespace ProductResonance
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {β : α → Type*} [∀ j,Fintype (β j)] [∀ j,DecidableEq (β j)]

/-- Tensor over a dependent finite family of vertex spaces. -/
def piTensor (A : ∀ j, Matrix (β j) (β j) ℂ) :
    Matrix (∀ j,β j) (∀ j,β j) ℂ :=
  fun x y => ∏ j, A j (x j) (y j)

theorem piTensor_mul (A B : ∀ j, Matrix (β j) (β j) ℂ) :
    piTensor (fun j => A j * B j) = piTensor A * piTensor B := by
  ext x y
  simp only [piTensor,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.prod_mul_distrib]

theorem piTensor_one : piTensor (fun j => (1 : Matrix (β j) (β j) ℂ)) = 1 := by
  ext x y
  by_cases h : x=y
  · subst y
    simp [piTensor,Matrix.one_apply]
  · have he : ∃ j, x j ≠ y j := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨j,hj⟩ := he
    rw [Matrix.one_apply_ne h]
    unfold piTensor
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

def liftFamily (i : α) (A : Matrix (β i) (β i) ℂ) :
    ∀ j, Matrix (β j) (β j) ℂ :=
  Function.update (fun j => 1) i A

theorem liftFamily_same (i : α) (A : Matrix (β i) (β i) ℂ) :
    liftFamily i A i = A := by simp [liftFamily]

theorem liftFamily_ne (i j : α) (h : j ≠ i) (A : Matrix (β i) (β i) ℂ) :
    liftFamily i A j = 1 := by simp [liftFamily,Function.update_of_ne h]

theorem piTensor_lift_entry (i : α) (A : Matrix (β i) (β i) ℂ) (x y : ∀ j, β j) :
    piTensor (liftFamily i A) x y =
      A (x i) (y i) * ∏ j ∈ ({i}ᶜ : Finset α), (1 : Matrix (β j) (β j) ℂ) (x j) (y j) := by
  unfold piTensor
  rw [Fintype.prod_eq_mul_prod_compl i,liftFamily_same]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [liftFamily_ne i j (by simpa using hj)]

def piLift (i : α) : Matrix (β i) (β i) ℂ →+* Matrix (∀ j, β j) (∀ j, β j) ℂ where
  toFun A := piTensor (liftFamily i A)
  map_zero' := by ext x y; simp [piTensor_lift_entry]
  map_one' := by
    have he : liftFamily i (1 : Matrix (β i) (β i) ℂ) = (fun j => 1) := by
      funext j
      by_cases h : j=i
      · subst j; simp [liftFamily_same]
      · simp [liftFamily_ne _ _ h]
    rw [he,piTensor_one]
  map_add' A B := by ext x y; simp [piTensor_lift_entry, Matrix.add_apply,add_mul]
  map_mul' A B := by
    rw [← piTensor_mul]
    congr 1
    funext j
    by_cases h : j=i
    · subst j; simp [liftFamily_same]
    · simp [liftFamily_ne _ _ h]

theorem piLift_apply (i : α) (A : Matrix (β i) (β i) ℂ) (x y : ∀ j,β j) :
    piLift i A x y = A (x i) (y i) *
      ∏ j ∈ ({i}ᶜ : Finset α), (1 : Matrix (β j) (β j) ℂ) (x j) (y j) :=
  piTensor_lift_entry i A x y

theorem piLift_smul (i : α) (a : ℂ) (A : Matrix (β i) (β i) ℂ) :
    piLift i (a • A) = a • piLift i A := by
  ext x y
  simp [piLift_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem continuous_piLift (i : α) : Continuous (piLift (β:=β) i) := by
  apply continuous_pi
  intro x
  apply continuous_pi
  intro y
  simp_rw [piLift_apply]
  exact (continuous_id.matrix_elem (x i) (y i)).mul continuous_const

theorem exp_piLift (i : α) (A : Matrix (β i) (β i) ℂ) :
    NormedSpace.exp (piLift i A) = piLift i (NormedSpace.exp A) :=
  (NormedSpace.map_exp (piLift i) (continuous_piLift i) A).symm

theorem piLift_commute (i j : α) (h : i ≠ j)
    (A : Matrix (β i) (β i) ℂ) (B : Matrix (β j) (β j) ℂ) :
    Commute (piLift i A) (piLift j B) := by
  change piTensor (liftFamily i A) * piTensor (liftFamily j B) =
    piTensor (liftFamily j B) * piTensor (liftFamily i A)
  rw [← piTensor_mul,← piTensor_mul]
  congr 1
  funext k
  by_cases hi : k=i
  · subst k; simp [liftFamily_same,liftFamily_ne _ _ h]
  · simp [liftFamily_ne _ _ hi]

/-- The exponential of any Cartesian sum, with no eigenbasis assumptions. -/
theorem exp_piSum_subset (H : ∀ j, Matrix (β j) (β j) ℂ) (s : Finset α) :
    NormedSpace.exp (∑ j ∈ s, piLift j (H j)) =
      piTensor (fun j => if j ∈ s then NormedSpace.exp (H j) else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [piTensor_one,NormedSpace.exp_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Matrix.exp_add_of_commute,exp_piLift,ih]
    · change piTensor (liftFamily i (NormedSpace.exp (H i))) * _ = _
      rw [← piTensor_mul]
      congr 1
      funext j
      by_cases hj : j=i
      · subst j; simp [liftFamily_same,hi]
      · simp [liftFamily_ne _ _ hj,hj]
    · exact Commute.sum_right s _ _ fun j hj => piLift_commute i j (fun h => hi (h ▸ hj)) _ _

theorem exp_piSum (H : ∀ j, Matrix (β j) (β j) ℂ) :
    NormedSpace.exp (∑ j, piLift j (H j)) =
      piTensor (fun j => NormedSpace.exp (H j)) := by
  simpa using exp_piSum_subset H Finset.univ

def piHamiltonian (H : ∀ j, Matrix (β j) (β j) ℂ) :
    Matrix (∀ j,β j) (∀ j,β j) ℂ := ∑ j, piLift j (H j)

theorem physicalEvolution_pi (H : ∀ j, Matrix (β j) (β j) ℂ) (t : ℝ) :
    physicalEvolution (piHamiltonian H) t =
      piTensor (fun j => physicalEvolution (H j) t) := by
  unfold physicalEvolution piHamiltonian
  rw [Finset.smul_sum]
  simp_rw [← piLift_smul]
  exact exp_piSum _

theorem physicalProbability_pi (H : ∀ j, Matrix (β j) (β j) ℂ) (t : ℝ)
    (x y : ∀ j, β j) :
    Complex.normSq (physicalEvolution (piHamiltonian H) t x y) =
      ∏ j, Complex.normSq (physicalEvolution (H j) t (x j) (y j)) := by
  rw [physicalEvolution_pi]
  exact map_prod Complex.normSq _ _

end
end ProductResonance
#print axioms ProductResonance.piTensor_mul
#print axioms ProductResonance.piLift_commute
#print axioms ProductResonance.exp_piSum
#print axioms ProductResonance.physicalProbability_pi
