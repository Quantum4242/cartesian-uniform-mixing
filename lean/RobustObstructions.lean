import RobustRational

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1000000

/-- Equal harmonic frequencies must have identical prescribed marginal moments. -/
theorem robust_collision (k l : RobustKind) (a b : ℝ) (j : Mode k) (h : Mode l)
    (heq : (j.val:ℝ)*a=(h.val:ℝ)*b)
    (hne : robustMoment k j≠robustMoment l h) :
    ¬ WeightedUAM (robustKind k) (robustKind l) a b := by
  intro hu
  obtain ⟨n,L,time,ht,hm⟩ := (weighted_robust_iff_moments k l a b).mp hu
  have hzero (r : RobustKind) : robustMoment r 0=1 := by cases r <;> simp [robustMoment]
  have h1 := hm j 0
  have h2 := hm 0 h
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one,one_mul,hzero] at h1 h2
  simp_rw [←mul_assoc,heq] at h1
  simp_rw [←mul_assoc] at h2
  exact hne (h1.symm.trans h2)

theorem edge_triangle_same_no (a : ℝ) :
    ¬ WeightedUAM .edge .triangle a a := by
  apply robust_collision .edge .triangle a a 1 1 <;> norm_num [robustMoment,momentDegree]

theorem path_triangle_same_no (a : ℝ) :
    ¬ WeightedUAM .path .triangle a a := by
  apply robust_collision .path .triangle a a 1 1 <;> norm_num [robustMoment,momentDegree]

theorem path_edge_double_no (a : ℝ) :
    ¬ WeightedUAM .path .edge a (2*a) := by
  apply robust_collision .path .edge a (2*a) 2 1 <;> norm_num [robustMoment,momentDegree]

theorem path_triangle_double_no (a : ℝ) :
    ¬ WeightedUAM .path .triangle a (2*a) := by
  apply robust_collision .path .triangle a (2*a) 2 1 <;> norm_num [robustMoment,momentDegree]

theorem path_path_double_no (a : ℝ) :
    ¬ WeightedUAM .path .path a (2*a) := by
  apply robust_collision .path .path a (2*a) 2 1 <;> norm_num [robustMoment,momentDegree]

theorem path_path_half_no (a : ℝ) :
    ¬ WeightedUAM .path .path a (a/2) := by
  apply robust_collision .path .path a (a/2) 1 2 <;> norm_num [robustMoment,momentDegree] <;> ring


theorem cosine_square_incompatible {n : ℕ} (L : Law (Fin n)) (x : Fin n→ℝ)
    (h1 : L.avg (fun i=>Real.cos (x i)*Real.cos (x i))=0)
    (h2 : L.avg (fun i=>Real.cos (2*x i))= -1/3) : False := by
  simp_rw [←pow_two] at h1
  simp_rw [Real.cos_two_mul] at h2
  rw [L.avg_sub,L.avg_smul,L.avg_const,h1] at h2
  norm_num at h2

theorem path_edge_same_no (a : ℝ) : ¬ WeightedUAM .path .edge a a := by
  intro hu
  obtain ⟨n,L,time,_,hm⟩ := (weighted_robust_iff_moments .path .edge a a).mp hu
  have h1 := hm 1 1
  have h2 := hm 2 0
  norm_num [robustMoment,momentDegree] at h1 h2
  exact cosine_square_incompatible L (fun i=>a*time i) h1 (by linarith [h2])

theorem path_path_same_no (a : ℝ) : ¬ WeightedUAM .path .path a a := by
  intro hu
  obtain ⟨n,L,time,_,hm⟩ := (weighted_robust_iff_moments .path .path a a).mp hu
  have h1 := hm 1 1
  have h2 := hm 2 0
  norm_num [robustMoment,momentDegree] at h1 h2
  exact cosine_square_incompatible L (fun i=>a*time i) h1 (by linarith [h2])

end
end ProductResonance
#print axioms ProductResonance.robust_collision
#print axioms ProductResonance.path_edge_same_no
#print axioms ProductResonance.path_path_same_no
