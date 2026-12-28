import MatrixCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod

open scoped BigOperators
namespace ProductResonance
noncomputable section

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
variable {β : α → Type*} [∀ j,Fintype (β j)] [∀ j,Nonempty (β j)]

/-- The joint readout on an arbitrary finite Cartesian product. -/
def piReadout (F : ∀ j, ι → β j → β j → ℝ) :
    ι → (∀ j,β j) → (∀ j,β j) → ℝ :=
  fun i x y => ∏ j, F j i (x j) (y j)

theorem piRowNormalized (F : ∀ j, ι → β j → β j → ℝ)
    (hF : ∀ j, RowNormalized (F j)) : RowNormalized (piReadout F) := by
  intro i x
  unfold piReadout
  rw [← Fintype.prod_sum]
  simp only [RowNormalized] at hF
  simp [hF]

/-- Relabelling the entire state space does not change uniformity. -/
theorem uniform_relabel {X Y : Type*} [Fintype X] [Fintype Y] (L : Law ι)
    (F : ι → X → X → ℝ) (e : X ≃ Y) :
    Uniform L F ↔ Uniform L (fun i y z => F i (e.symm y) (e.symm z)) := by
  have hc := Fintype.card_congr e
  constructor
  · intro h y z
    simpa only [hc] using h (e.symm y) (e.symm z)
  · intro h x y
    simpa only [e.symm_apply_apply,← hc] using h (e x) (e y)

theorem pi_split_readout (F : ∀ j, ι → β j → β j → ℝ) (p : α → Prop)
    [DecidablePred p] (i : ι) (x y : ∀ j,β j) :
    piReadout F i x y =
      productReadout
        (piReadout (fun j : {j // p j} => F j))
        (piReadout (fun j : {j // ¬ p j} => F j))
        i ((Equiv.piEquivPiSubtypeProd p β) x) ((Equiv.piEquivPiSubtypeProd p β) y) := by
  unfold piReadout productReadout
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun j => F j i (x j) (y j))).symm

/-- Arbitrary subset marginalization, including the empty subset.
A common-time law for the full product forces the same law for every
subproduct, without assuming independence of observation times. -/
theorem piUniform_subset (L : Law ι)
    (F : ∀ j, ι → β j → β j → ℝ) (hF : ∀ j,RowNormalized (F j))
    (h : Uniform L (piReadout F)) (p : α → Prop) [DecidablePred p] :
    Uniform L (piReadout (fun j : {j // p j} => F j)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p β
  have hU := (uniform_relabel L (piReadout F) e).mp h
  have hpoint (i : ι) (x y : (∀ j : {j // p j},β j) × (∀ j : {j // ¬p j},β j)) :
      piReadout F i (e.symm x) (e.symm y) =
        productReadout (piReadout (fun j : {j // p j} => F j))
          (piReadout (fun j : {j // ¬p j} => F j)) i x y := by
    simpa only [e,Equiv.apply_symm_apply] using pi_split_readout F p i (e.symm x) (e.symm y)
  have hp : Uniform L (productReadout (piReadout (fun j : {j // p j} => F j))
          (piReadout (fun j : {j // ¬p j} => F j))) := by
    intro x y
    have he := hU x y
    simpa only [hpoint] using he
  exact productUniform_left L _ _ (piRowNormalized (fun j : {j // ¬p j} => F j) (fun j => hF j)) hp

end
end ProductResonance
#print axioms ProductResonance.piUniform_subset
