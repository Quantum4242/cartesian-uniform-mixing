import BipartitePhysical

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem physical_complete_size (n : ℕ) (hn : 2 ≤ n) (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (fun k i j =>
      Complex.normSq (physicalEvolution (completeAdj n) (time k) i j))) :
    n ≤ 4 := by
  apply complete_graph_size_bound n hn L (fun k => (n:ℝ)*time k)
  intro i j
  simpa only [complete_probability_readout n (by omega)] using h i j

theorem bipartite_moments (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (L : Law ι) (c : ι → ℝ)
    (h : Uniform L (fun k => bipartiteReadout a b (c k))) :
    let m := L.avg c
    let s := L.avg (fun k => (c k)^2)
    s = 1-((a:ℝ)*(b:ℝ))/((a:ℝ)+(b:ℝ)) ∧
    (2 ≤ a → 1-2*m+s=(a:ℝ)^2/((a:ℝ)+(b:ℝ))) ∧
    (2 ≤ b → 1-2*m+s=(b:ℝ)^2/((a:ℝ)+(b:ℝ))) := by
  dsimp
  have ha0 : (a:ℝ) ≠ 0 := by positivity
  have hb0 : (b:ℝ) ≠ 0 := by positivity
  have hN : (a:ℝ)+(b:ℝ) ≠ 0 := by positivity
  let x : Fin a := ⟨0,ha⟩
  let y : Fin b := ⟨0,hb⟩
  have hc := h (.inl x) (.inr y)
  simp only [bipartiteReadout,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at hc
  have hc' : (fun k => (1-(c k)^2)/((a:ℝ)*(b:ℝ))) =
      fun k => (1/((a:ℝ)*(b:ℝ)))*(1-(c k)^2) := by funext k; ring
  rw [hc',L.avg_smul,L.avg_sub,L.avg_const] at hc
  have hA (d : ℕ) (hd : 0<d) :
      L.avg (fun k => ((c k-1)/(d:ℝ))^2) =
      (1-2*L.avg c+L.avg (fun k => (c k)^2))/(d:ℝ)^2 := by
    have he : (fun k => ((c k-1)/(d:ℝ))^2) =
      fun k => (1/(d:ℝ)^2)*(1-2*c k+(c k)^2) := by funext k; ring
    rw [he,L.avg_smul,L.avg_add,L.avg_sub,L.avg_const,L.avg_smul]
    ring
  refine ⟨?_,?_,?_⟩
  · field_simp [ha0,hb0,hN] at hc ⊢
    nlinarith
  · intro ha2
    let x1 : Fin a := ⟨1,by omega⟩
    have hx : x ≠ x1 := by intro he; have := congrArg Fin.val he; simp [x,x1] at this
    have he := h (.inl x) (.inl x1)
    simp only [bipartiteReadout,if_neg hx,zero_add,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at he
    rw [hA a ha] at he
    field_simp [ha0,hN] at he ⊢
    nlinarith
  · intro hb2
    let y1 : Fin b := ⟨1,by omega⟩
    have hy : y ≠ y1 := by intro he; have := congrArg Fin.val he; simp [y,y1] at this
    have he := h (.inr y) (.inr y1)
    simp only [bipartiteReadout,if_neg hy,zero_add,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at he
    rw [hA b hb] at he
    field_simp [hb0,hN] at he ⊢
    nlinarith

theorem physical_bipartite_size (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (fun k i j => Complex.normSq
      (physicalEvolution (bipartiteAdj a b) (time k) i j))) :
      (a=1 ∧ b≤3) ∨ (b=1 ∧ a≤3) ∨ (a=2 ∧ b=2) := by
  let c : ι → ℝ := fun k => Real.cos (bipartiteRadius a b*time k)
  have hr : Uniform L (fun k => bipartiteReadout a b (c k)) := by
    intro i j
    simpa only [bipartite_probability_readout a b ha hb,c] using h i j
  obtain ⟨hc,hA,hB⟩ := bipartite_moments a b ha hb L c hr
  exact bipartite_sizes a b ha hb (L.avg c) (L.avg (fun k => (c k)^2))
    (L.avg_nonneg _ (fun k => sq_nonneg _))
    (L.cos_mean_bounds (fun k => bipartiteRadius a b*time k)).1
    (L.second_ge_mean_sq c) hc hA hB

end
end ProductResonance
#print axioms ProductResonance.physical_complete_size
#print axioms ProductResonance.bipartite_moments
#print axioms ProductResonance.physical_bipartite_size
