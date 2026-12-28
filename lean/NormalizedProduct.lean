import CompatibleClocks
import PhysicalCount

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1000000
variable {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
variable [Nonempty α] [Nonempty β] [Nonempty γ]

/-- Unit-normalized entries make every forced uniform factor exactly one. -/
def scaledReadout (F : ι → α → α → ℝ) (i : ι) (x y : α) : ℝ :=
  (Fintype.card α:ℝ)*F i x y

theorem scaled_select_sum (F : ι → α → α → ℝ) (hF : RowNormalized F)
    (i : ι) (x y : α) (A : Prop) [Decidable A] [DecidableEq α] :
    (∑ z : α, (if A then if z=y then 1 else 0 else (Fintype.card α:ℝ)⁻¹) *
       scaledReadout F i x z) = if A then scaledReadout F i x y else 1 := by
  have hn : (Fintype.card α:ℝ)≠0 := by positivity
  by_cases ha : A
  · simp [ha]
  · simp only [ha,if_false,scaledReadout,← mul_assoc,inv_mul_cancel₀ hn,one_mul,hF i x]

theorem selection_weights_sum (y : α) (A : Prop) [Decidable A] [DecidableEq α] :
    (∑ z : α, (if A then if z=y then (1:ℝ) else 0 else (Fintype.card α:ℝ)⁻¹)) = 1 := by
  have hn : (Fintype.card α:ℝ)≠0 := by positivity
  by_cases ha : A
  · simp [ha]
  · simp [ha,nsmul_eq_mul,hn]

/-- A selected subproduct of a jointly uniform triple has normalized average one.
No finite enumeration of possible selected subsets is used. -/
theorem optional_triple_average (L : Law ι)
    (F : ι → α → α → ℝ) (G : ι → β → β → ℝ) (H : ι → γ → γ → ℝ)
    (hF : RowNormalized F) (hG : RowNormalized G) (hH : RowNormalized H)
    (hu : Uniform L (productReadout F (productReadout G H)))
    (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (x y : α × β × γ) :
    L.avg (fun i => (if A then scaledReadout F i x.1 y.1 else 1) *
        (if B then scaledReadout G i x.2.1 y.2.1 else 1) *
        (if C then scaledReadout H i x.2.2 y.2.2 else 1)) = 1 := by
  classical
  let f a i := scaledReadout F i x.1 a
  let g b i := scaledReadout G i x.2.1 b
  let h c i := scaledReadout H i x.2.2 c
  let u (a : α) : ℝ := if A then if a=y.1 then 1 else 0 else (Fintype.card α:ℝ)⁻¹
  let v (b : β) : ℝ := if B then if b=y.2.1 then 1 else 0 else (Fintype.card β:ℝ)⁻¹
  let w (c : γ) : ℝ := if C then if c=y.2.2 then 1 else 0 else (Fintype.card γ:ℝ)⁻¹
  have hm (a : α) (b : β) (c : γ) :
      L.avg (fun i => f a i*g b i*h c i) = (1:ℝ)*1*1 := by
    have hh := hu x (a,b,c)
    simp only [productReadout,Fintype.card_prod,Nat.cast_mul] at hh
    have he : (fun i => f a i*g b i*h c i) =
      (fun i => ((Fintype.card α:ℝ)*(Fintype.card β:ℝ)*(Fintype.card γ:ℝ)) *
        (F i x.1 a*(G i x.2.1 b*H i x.2.2 c))) := by
      funext i; simp [f,g,h,scaledReadout]; ring
    rw [he,L.avg_smul,hh]
    have ha : (Fintype.card α:ℝ)≠0 := by positivity
    have hb : (Fintype.card β:ℝ)≠0 := by positivity
    have hc : (Fintype.card γ:ℝ)≠0 := by positivity
    field_simp
  have he := avg_three_span L f g h u v w (fun _=>1) (fun _=>1) (fun _=>1) hm
  have h1 (i : ι) : (∑ a,u a*f a i) = if A then scaledReadout F i x.1 y.1 else 1 :=
    scaled_select_sum F hF i x.1 y.1 A
  have h2 (i : ι) : (∑ b,v b*g b i) = if B then scaledReadout G i x.2.1 y.2.1 else 1 :=
    scaled_select_sum G hG i x.2.1 y.2.1 B
  have h3 (i : ι) : (∑ c,w c*h c i) = if C then scaledReadout H i x.2.2 y.2.2 else 1 :=
    scaled_select_sum H hH i x.2.2 y.2.2 C
  have hu' : (∑ a,u a)=1 := selection_weights_sum y.1 A
  have hv' : (∑ b,v b)=1 := selection_weights_sum y.2.1 B
  have hw' : (∑ c,w c)=1 := selection_weights_sum y.2.2 C
  simp_rw [h1,h2,h3,mul_one,hu',hv',hw'] at he
  simpa only [mul_one] using he

def pickFirst {V : Type*} [Nonempty V] {n : ℕ} (x : Fin n → V) : V :=
  if hn : 0<n then x ⟨0,hn⟩ else Classical.choice inferInstance

/-- Repeated factors collapse under a forced clock; otherwise only zero or
one copy is allowed. -/
theorem collapse_fin {V : Type*} [Nonempty V] (n : ℕ) (R : V → V → ℝ)
    (x y : Fin n → V) (A : Prop) [Decidable A]
    (hA : A → ∀ j, R (x j) (y j)=1) (hn : ¬ A → n≤1) :
    (∏ j,R (x j) (y j)) =
      if 0<n ∧ ¬A then R (pickFirst x) (pickFirst y) else 1 := by
  by_cases ha : A
  · simp [ha,hA ha]
  · by_cases hpos : 0<n
    · let j : Fin n := ⟨0,hpos⟩
      have hj (k : Fin n) : k=j := Fin.ext (by have := hn ha; have := k.isLt; omega)
      rw [Finset.prod_eq_single j]
      · simp [hpos,ha,pickFirst,j]
      · intro b _ hbj; exact (hbj (hj b)).elim
      · simp
    · have hz : n=0 := by omega
      subst n
      simp [pickFirst]

theorem normalized_pi_uniform {J : Type*} [Fintype J] [DecidableEq J]
    {V : J → Type*} [∀ j,Fintype (V j)] [∀ j,Nonempty (V j)]
    (L : Law ι) (F : ∀ j,ι → V j → V j → ℝ)
    (h : ∀ x y : ∀ j,V j,
      L.avg (fun i => ∏ j,scaledReadout (F j) i (x j) (y j))=1) :
    Uniform L (piReadout F) := by
  intro x y
  have hu := h x y
  unfold scaledReadout at hu
  simp_rw [Finset.prod_mul_distrib] at hu
  rw [L.avg_smul] at hu
  have hp : ((∏ j,(Fintype.card (V j):ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>by positivity)
  unfold piReadout
  rw [Fintype.card_pi,Nat.cast_prod]
  apply (eq_div_iff hp).mpr
  linarith [hu]

end
end ProductResonance
#print axioms ProductResonance.optional_triple_average
#print axioms ProductResonance.collapse_fin
#print axioms ProductResonance.normalized_pi_uniform
