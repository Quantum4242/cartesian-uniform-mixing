import MultiProductCore

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
variable {β : α → Type*} [∀ j,Fintype (β j)] [∀ j,Nonempty (β j)]

theorem pi_readout_splitAt (F : ∀ j, ι → β j → β j → ℝ) (j : α)
    (i : ι) (x y : β j × (∀ l : {l // l ≠ j}, β l)) :
    piReadout F i ((Equiv.piSplitAt j β).symm x) ((Equiv.piSplitAt j β).symm y) =
      productReadout (F j) (piReadout (fun k : {k // k ≠ j} => F k)) i x y := by
  classical
  unfold piReadout productReadout
  rw [Fintype.prod_eq_mul_prod_compl j]
  rw [Finset.prod_subtype (F := inferInstance) ({j}ᶜ : Finset α) (by simp : ∀ l, l ∈ ({j}ᶜ : Finset α) ↔ l ≠ j)]
  simp [Equiv.piSplitAt]
  left
  apply Finset.prod_congr rfl
  intro l _
  simp [l.property]

theorem piUniform_splitAt (L : Law ι) (F : ∀ j, ι → β j → β j → ℝ)
    (h : Uniform L (piReadout F)) (j : α) :
    Uniform L (productReadout (F j) (piReadout (fun k : {k // k ≠ j} => F k))) := by
  classical
  have hU := (uniform_relabel L (piReadout F) (Equiv.piSplitAt j β)).mp h
  intro x y
  simpa only [pi_readout_splitAt] using hU x y

theorem piUniform_single (L : Law ι) (F : ∀ j, ι → β j → β j → ℝ)
    (hF : ∀ j, RowNormalized (F j)) (h : Uniform L (piReadout F)) (j : α) :
    Uniform L (F j) :=
  productUniform_left L _ _ (piRowNormalized (fun k : {k // k ≠ j} => F k) (fun k => hF k)) (piUniform_splitAt L F h j)

theorem piUniform_pair (L : Law ι) (F : ∀ j, ι → β j → β j → ℝ)
    (hF : ∀ j, RowNormalized (F j)) (h : Uniform L (piReadout F))
    (j k : α) (hjk : k ≠ j) : Uniform L (productReadout (F j) (F k)) := by
  classical
  let G := fun l : {l // l ≠ j} => F l
  let k' : {l // l ≠ j} := ⟨k,hjk⟩
  let e := (Equiv.refl (β j)).prodCongr (Equiv.piSplitAt k' (fun l => β l))
  have hU := (uniform_relabel L _ e).mp (piUniform_splitAt L F h j)
  have hp : Uniform L (productReadout (productReadout (F j) (F k))
      (piReadout (fun l : {l : {l // l ≠ j} // l ≠ k'} => F l))) := by
    let e' := Equiv.prodAssoc (β j) (β k) (∀ l : {l : {l // l ≠ j} // l ≠ k'}, β l)
    apply (uniform_relabel L _ e').mpr
    intro x y
    have he := hU x y
    change L.avg (fun i => productReadout (F j) (piReadout G) i (e.symm x) (e.symm y)) = _ at he
    have hpoint (i : ι) : productReadout (F j) (piReadout G) i (e.symm x) (e.symm y) =
        productReadout (productReadout (F j) (F k)) (piReadout
          (fun l : {l : {l // l ≠ j} // l ≠ k'} => F l)) i (e'.symm x) (e'.symm y) := by
      unfold productReadout
      change F j i x.1 y.1 * piReadout G i
        ((Equiv.piSplitAt k' _).symm x.2) ((Equiv.piSplitAt k' _).symm y.2) = _
      rw [pi_readout_splitAt]
      simp [productReadout,e',G,k',mul_assoc]

    simpa only [hpoint] using he
  exact productUniform_left L _ _ (piRowNormalized (fun l : {l : {l // l ≠ j} // l ≠ k'} => F l) (fun l => hF l)) hp
end
end ProductResonance
#print axioms ProductResonance.piUniform_single
#print axioms ProductResonance.piUniform_pair
