import RobustPairMoments

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

theorem robust_marginal_moments (k : RobustKind) (L : Law ι) (time : ι → ℝ)
    (hu : Uniform L (fun i => phaseReadout (robustKind k) (time i))) :
    ∀ j : Mode k,L.avg (fun i=>Real.cos ((j.val:ℝ)*time i))=robustMoment k j := by
  cases k
  · change Uniform L (fun i => completeReadout 2 (Real.cos (time i))) at hu
    have h := (completeReadout_moment 2 (by decide) L _).mp hu
    norm_num at h
    intro j
    change Fin 2 at j
    fin_cases j <;> simp [robustMoment,L.avg_const] <;> linarith
  · change Uniform L (fun i => completeReadout 3 (Real.cos (time i))) at hu
    have h := (completeReadout_moment 3 (by decide) L _).mp hu
    norm_num at h
    intro j
    change Fin 2 at j
    fin_cases j <;> simp [robustMoment,L.avg_const] <;> linarith
  · change Uniform L (fun i => bipartiteReadout 1 2 (Real.cos (time i))) at hu
    obtain ⟨hs,_,hm⟩ := bipartite_moments 1 2 (by decide) (by decide) L (fun i=>Real.cos (time i)) hu
    have he := hm (by decide)
    norm_num at hs he
    have hmean : L.avg (fun i=>Real.cos (time i))=0 := by linarith
    intro j
    change Fin 3 at j
    fin_cases j
    · simp [robustMoment,L.avg_const]
    · simpa [robustMoment] using hmean
    · simp only [robustMoment,Fin.val_two, Nat.reduceEqDiff,ite_false, Nat.cast_ofNat]
      simp_rw [Real.cos_two_mul]
      rw [L.avg_sub,L.avg_smul,L.avg_const,hs]
      norm_num

theorem robust_affine_mode (k : RobustKind) (time : ι → ℝ) (j : Mode k) :
    ∃ c : ℝ, ∃ u : kindVertex (robustKind k) × kindVertex (robustKind k) → ℝ,
      affineReadout (fun i => phaseReadout (robustKind k) (time i)) c u =
        fun i => Real.cos ((j.val:ℝ)*time i) := by
  classical
  cases k
  · change Fin 2 at j
    change ∃ c : ℝ, ∃ u : Fin 2 × Fin 2 → ℝ,
      affineReadout (fun i => completeReadout 2 (Real.cos (time i))) c u =
        fun i => Real.cos ((j.val:ℝ)*time i)
    fin_cases j
    · refine ⟨1,fun _=>0,?_⟩
      funext i; simp [affineReadout]
    · obtain ⟨u,hu⟩ := complete_cos_affine 2 (by decide) (fun i => Real.cos (time i))
      exact ⟨1,u,by simpa using hu⟩
  · change Fin 2 at j
    change ∃ c : ℝ, ∃ u : Fin 3 × Fin 3 → ℝ,
      affineReadout (fun i => completeReadout 3 (Real.cos (time i))) c u =
        fun i => Real.cos ((j.val:ℝ)*time i)
    fin_cases j
    · refine ⟨1,fun _=>0,?_⟩
      funext i; simp [affineReadout]
    · obtain ⟨u,hu⟩ := complete_cos_affine 3 (by decide) (fun i => Real.cos (time i))
      exact ⟨1,u,by simpa using hu⟩
  · change Fin 3 at j
    change ∃ c : ℝ, ∃ u : (Fin 1 ⊕ Fin 2) × (Fin 1 ⊕ Fin 2) → ℝ,
      affineReadout (fun i => bipartiteReadout 1 2 (Real.cos (time i))) c u =
        fun i => Real.cos ((j.val:ℝ)*time i)
    fin_cases j
    · refine ⟨1,fun _=>0,?_⟩
      funext i; simp [affineReadout]
    · obtain ⟨c,u,hu⟩ := bipartite_cos_affine_right 1 2 (by decide) (fun i=>Real.cos (time i))
      exact ⟨c,u,by simpa using hu⟩
    · let x : Fin 1 ⊕ Fin 2 := Sum.inl 0
      refine ⟨-1,fun jk=>if jk=(x,x) then 2 else 0,?_⟩
      funext i
      simp [affineReadout,ite_mul,x,bipartiteReadout,Real.cos_two_mul] <;> ring

theorem robust_pair_joint_moments (k l : RobustKind) (L : Law ι) (x y : ι→ℝ)
    (hu : Uniform L (productReadout (fun i=>phaseReadout (robustKind k) (x i))
      (fun i=>phaseReadout (robustKind l) (y i)))) :
    ∀ j : Mode k, ∀ h : Mode l,L.avg (fun i=>Real.cos ((j.val:ℝ)*x i)*
      Real.cos ((h.val:ℝ)*y i)) = robustMoment k j*robustMoment l h := by
  intro j h
  obtain ⟨c,u,hc⟩ := robust_affine_mode k x j
  obtain ⟨d,v,hd⟩ := robust_affine_mode l y h
  have hF := phase_rows (robustKind k) x
  have hG := phase_rows (robustKind l) y
  have he := productUniform_affine_factor L _ _ hF hG hu c d u v
  rw [hc,hd] at he
  rw [robust_marginal_moments k L x (productUniform_left L _ _ hG hu) j,
    robust_marginal_moments l L y (productUniform_right L _ _ hF hu) h] at he
  exact he

theorem weighted_robust_iff_moments (k l : RobustKind) (a b : ℝ) :
    WeightedUAM (robustKind k) (robustKind l) a b ↔
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n→ℝ), (∀ i,0<time i) ∧
      ∀ j : Mode k, ∀ h : Mode l,L.avg (fun i=>Real.cos ((j.val:ℝ)*(a*time i))*
      Real.cos ((h.val:ℝ)*(b*time i))) = robustMoment k j*robustMoment l h := by
  constructor
  · rintro ⟨n,L,time,ht,hu⟩
    exact ⟨n,L,time,ht,robust_pair_joint_moments k l L _ _
      ((weighted_pair_physical_iff L time _ _ a b).mp hu)⟩
  · rintro ⟨n,L,time,ht,hm⟩
    exact ⟨n,L,time,ht,(weighted_pair_physical_iff L time _ _ a b).mpr
      (robust_pair_moment_uniform k l a b L time hm)⟩

end
end ProductResonance
#print axioms ProductResonance.robust_pair_joint_moments
#print axioms ProductResonance.weighted_robust_iff_moments
