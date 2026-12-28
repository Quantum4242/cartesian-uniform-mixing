import PhysicalSize
import ReadoutBridge

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem bipartiteReadout_row (a b : ℕ) (ha : 0<a) (hb : 0<b) (c : ι → ℝ) :
    RowNormalized (fun k => bipartiteReadout a b (c k)) := by
  classical
  have ha0 : (a:ℝ) ≠ 0 := by positivity
  have hb0 : (b:ℝ) ≠ 0 := by positivity
  have hs (d : ℕ) (hd : 0<d) (x : Fin d) (v : ℝ) :
      ∑ y : Fin d, ((if x=y then 1 else 0)+v)^2 = 1+2*v+(d:ℝ)*v^2 := by
    have he (y : Fin d) : ((if x=y then (1:ℝ) else 0)+v)^2 =
        (if x=y then 1+2*v else 0)+v^2 := by split <;> ring
    simp_rw [he, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq, nsmul_eq_mul]
  intro k x
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    simp only [bipartiteReadout]
    rw [hs a ha]
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  | inr x =>
    simp only [bipartiteReadout]
    rw [hs b hb]
    simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

theorem bipartite_cos_affine_right (a b : ℕ) (hb : 2≤b) (c : ι → ℝ) :
    ∃ d : ℝ, ∃ u : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) → ℝ,
       affineReadout (fun k => bipartiteReadout a b (c k)) d u = c := by
  classical
  let x : Fin b := ⟨0,by omega⟩
  let y : Fin b := ⟨1,by omega⟩
  have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x,y] at this
  refine ⟨1-(b:ℝ)/2, fun jk =>
    (if jk=(Sum.inr x,Sum.inr x) then (b:ℝ)/2 else 0) -
    (if jk=(Sum.inr x,Sum.inr y) then (b:ℝ)/2 else 0), ?_⟩
  funext k
  unfold affineReadout
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,bipartiteReadout,if_pos rfl,if_neg hxy]
  have hb0 : (b:ℝ) ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem claw_matrix_clock (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (fun k => bipartiteReadout 1 3 (Real.cos (Real.sqrt 3*time k))))
    (i : ι) (hi : 0 < L.weight i) : Real.cos (Real.sqrt 3*time i) = -1/2 := by
  obtain ⟨hs,_,hm⟩ := bipartite_moments 1 3 (by decide) (by decide) L _ h
  have he := hm (by decide)
  norm_num at hs he
  have hmean : L.avg (fun k => Real.cos (Real.sqrt 3*time k)) = -1/2 := by linarith
  exact claw_forces_clock L (fun k => Real.sqrt 3*time k) hmean hs i hi

theorem square_matrix_clock (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (fun k => bipartiteReadout 2 2 (Real.cos (2*time k))))
    (i : ι) (hi : 0 < L.weight i) : Real.cos (4*time i) = -1 := by
  have hs := (bipartite_moments 2 2 (by decide) (by decide) L _ h).1
  norm_num at hs
  exact repeated_edge_forces_clock L time hs i hi

theorem repeated_bipartite_path_no_uniform (L : Law ι) (c : ι → ℝ)
    (h : Uniform L (productReadout (fun k => bipartiteReadout 1 2 (c k))
      (fun k => bipartiteReadout 1 2 (c k)))) : False := by
  have hn := bipartiteReadout_row 1 2 (by decide) (by decide) c
  obtain ⟨hs,_,hm⟩ := bipartite_moments 1 2 (by decide) (by decide) L _
    (productUniform_left L _ _ hn h)
  have he := hm (by decide)
  norm_num at hs he
  have hm0 : L.avg c = 0 := by linarith
  obtain ⟨d,u,hu⟩ := bipartite_cos_affine_right 1 2 (by decide) c
  have hv := productUniform_affine_factor L _ _ hn hn h d d u u
  rw [hu,hm0] at hv
  simp only [← pow_two] at hv
  linarith

end
end ProductResonance
#print axioms ProductResonance.bipartiteReadout_row
#print axioms ProductResonance.bipartite_cos_affine_right
#print axioms ProductResonance.claw_matrix_clock
#print axioms ProductResonance.square_matrix_clock
#print axioms ProductResonance.repeated_bipartite_path_no_uniform
