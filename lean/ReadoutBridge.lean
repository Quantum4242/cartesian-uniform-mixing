import ElementaryCore

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem complete_cos_affine (n : ℕ) (hn : 2 ≤ n) (c : ι → ℝ) :
    ∃ u : Fin n × Fin n → ℝ,
      affineReadout (fun k => completeReadout n (c k)) 1 u = c := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he; have := congrArg Fin.val he; simp [i,j] at this
  refine ⟨fun jk => if jk = (i,j) then -(n:ℝ)^2/2 else 0, ?_⟩
  funext k
  unfold affineReadout
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    completeReadout, if_neg hij, zero_add]
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem path_cos_affine (c : ι → ℝ) :
    ∃ u : Fin 3 × Fin 3 → ℝ,
      affineReadout (fun k => pathReadout (c k)) 0 u = c := by
  classical
  refine ⟨fun jk => (if jk=(0,0) then (1:ℝ) else 0) -
    (if jk=(0,1) then 1 else 0), ?_⟩
  funext k
  unfold affineReadout
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, pathReadout_cos]

theorem repeated_complete_variance (n : ℕ) (hn : 2 ≤ n) (L : Law ι) (c : ι → ℝ)
    (h : Uniform L (productReadout (fun k => completeReadout n (c k))
      (fun k => completeReadout n (c k)))) :
    L.avg (fun k => c k ^ 2) = (L.avg c)^2 := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨u,hu⟩ := complete_cos_affine n hn c
  have he := productUniform_affine_factor L _ _
    (completeReadout_row n c) (completeReadout_row n c) h 1 1 u u
  rw [hu] at he
  simpa [pow_two] using he

theorem repeated_path_no_uniform (L : Law ι) (c : ι → ℝ)
    (h : Uniform L (productReadout (fun k => pathReadout (c k))
      (fun k => pathReadout (c k)))) : False := by
  obtain ⟨u,hu⟩ := path_cos_affine c
  have he := productUniform_affine_factor L _ _
    (pathReadout_row c) (pathReadout_row c) h 0 0 u u
  rw [hu] at he
  have hm := (pathReadout_moments L c).mp
    (productUniform_left L _ _ (pathReadout_row c) h)
  rw [hm.1] at he
  have hp : L.avg (fun k => c k*c k)=L.avg (fun k => c k^2) := by simp [pow_two]
  rw [hp,hm.2] at he
  norm_num at he

theorem repeated_edge_matrix_clock (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (productReadout
      (fun k => completeReadout 2 (Real.cos (2*time k)))
      (fun k => completeReadout 2 (Real.cos (2*time k)))))
    (i : ι) (hi : 0 < L.weight i) : Real.cos (4*time i) = -1 := by
  have hmean := (completeReadout_moment 2 (by decide) L _).mp
    (productUniform_left L _ _ (completeReadout_row 2 _) h)
  have hv := repeated_complete_variance 2 (by decide) L _ h
  norm_num at hmean
  rw [hmean] at hv
  norm_num at hv
  exact repeated_edge_forces_clock L time hv i hi

theorem repeated_triangle_matrix_clock (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (productReadout
      (fun k => completeReadout 3 (Real.cos (3*time k)))
      (fun k => completeReadout 3 (Real.cos (3*time k)))))
    (i : ι) (hi : 0 < L.weight i) : Real.cos (3*time i) = -1/2 := by
  have hmean := (completeReadout_moment 3 (by decide) L _).mp
    (productUniform_left L _ _ (completeReadout_row 3 _) h)
  norm_num at hmean
  have hv := repeated_complete_variance 3 (by decide) L _ h
  simpa [neg_div] using L.variance_zero_on_support _ _ hmean (by rw [hv,hmean]) i hi

end
end ProductResonance

#print axioms ProductResonance.complete_cos_affine
#print axioms ProductResonance.path_cos_affine
#print axioms ProductResonance.repeated_complete_variance
#print axioms ProductResonance.repeated_path_no_uniform
#print axioms ProductResonance.repeated_edge_matrix_clock
#print axioms ProductResonance.repeated_triangle_matrix_clock


