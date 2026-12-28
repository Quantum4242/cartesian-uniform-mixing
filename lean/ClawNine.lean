import ClawExceptions

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 300000

def nineLabel (i : Fin 3) : ℕ := 1+3*i.val

def nineAngle (i : Fin 3) : ℝ := (nineLabel i:ℝ)*(2*Real.pi)/9

def nineCos (i : Fin 3) : ℝ := Real.cos (nineAngle i)
theorem nineCos_eq (i : Fin 3) : nineCos i=Real.cos (nineAngle i) := rfl

theorem orbit_cos_sum (x : ℝ) :
    Real.cos x+Real.cos (x+2*Real.pi/3)+Real.cos (x+4*Real.pi/3)=0 := by
  rw [show x+4*Real.pi/3=(x-2*Real.pi/3)+2*Real.pi by ring,Real.cos_add_two_pi,
      Real.cos_add,Real.cos_sub,cos_two_pi_over_three]
  ring

theorem nine_cos_sum :
    ∑ i : Fin 3,nineCos i=0 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,nineCos,nineAngle,nineLabel]
  norm_num
  convert orbit_cos_sum (2*Real.pi/9) using 1 <;> ring

theorem nine_cos_double_sum :
    ∑ i : Fin 3,Real.cos (2*nineAngle i)=0 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,nineAngle,nineLabel]
  norm_num
  have h := orbit_cos_sum (4*Real.pi/9)
  rw [show 4*Real.pi/9+2*Real.pi/3=2*(7*(2*Real.pi)/9)-2*Real.pi by ring,
      Real.cos_sub_two_pi,
      show 4*Real.pi/9+4*Real.pi/3=2*(4*(2*Real.pi)/9) by ring,
      show 4*Real.pi/9=2*(2*Real.pi/9) by ring] at h
  linarith

theorem nine_cos_square_sum : ∑ i : Fin 3,nineCos i^2=3/2 := by
  have h := nine_cos_double_sum
  simp_rw [Real.cos_two_mul,← nineCos_eq] at h
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  linarith

theorem nine_cube_identity (i : Fin 3) : 4*nineCos i^3=3*nineCos i-1/2 := by
  have h := Real.cos_three_mul (nineAngle i)
  have hc : Real.cos (3*nineAngle i)= -1/2 := by
    rw [show 3*nineAngle i=((nineLabel i:ℕ):ℤ)*(2*Real.pi/3) by
      push_cast; unfold nineAngle; ring,cos_thirds_int]
    have hn : ¬(3:ℤ)∣((nineLabel i:ℕ):ℤ) := by
      unfold nineLabel
      push_cast
      omega
    simp only [hn,ite_false]
  rw [hc,← nineCos_eq] at h
  linarith

theorem nine_cos_cube_sum : ∑ i : Fin 3,nineCos i^3= -3/8 := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl
    (fun i _=>nine_cube_identity i)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [nine_cos_sum] at h
  linarith

theorem nine_cos_fourth_sum : ∑ i : Fin 3,nineCos i^4=9/8 := by
  have h' (i : Fin 3) : 4*nineCos i^4=3*nineCos i^2-(1/2)*nineCos i := by
    linear_combination nineCos i * nine_cube_identity i
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl
    (fun i _=>h' i)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [nine_cos_sum,nine_cos_square_sum] at h
  linarith

def nineWeight (i : Fin 3) : ℝ := (17-4*nineCos i-16*nineCos i^2)/27

theorem nineWeight_nonneg (i : Fin 3) : 0≤nineWeight i := by
  have hmin : -1≤nineCos i := Real.neg_one_le_cos _
  have hmax : nineCos i≤1 := Real.cos_le_one _
  have hc := nine_cube_identity i
  by_cases hn : nineCos i≤0
  · have hs : nineCos i^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hmax) (by linarith : 0≤1+nineCos i)]
    unfold nineWeight
    linarith
  · have hp : 0<nineCos i := lt_of_not_ge hn
    have hb : nineCos i≤7/8 := by
      by_contra! hbad
      have hs : 0≤nineCos i^2-(7/8:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbad.le) (by linarith : 0≤nineCos i+7/8)]
      have he := mul_nonneg hp.le hs
      nlinarith
    have hs : nineCos i^2≤(7/8:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤nineCos i+7/8)]
    unfold nineWeight
    linarith

theorem nineWeight_sum : ∑ i : Fin 3,nineWeight i=1 := by
  simp only [nineWeight,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [nine_cos_sum,nine_cos_square_sum]
  norm_num

def nineLaw : Law (Fin 3) := ⟨nineWeight,nineWeight_nonneg,nineWeight_sum⟩

theorem nineLaw_cos : nineLaw.avg nineCos=0 := by
  unfold Law.avg
  have he (i : Fin 3) : nineLaw.weight i*nineCos i =
      (17*nineCos i-4*nineCos i^2-16*nineCos i^3)/27 := by
    change nineWeight i*nineCos i=_
    unfold nineWeight
    ring
  simp_rw [he,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [nine_cos_sum,nine_cos_square_sum,nine_cos_cube_sum]
  norm_num

theorem nineLaw_square : nineLaw.avg (fun i=>nineCos i^2)=1/3 := by
  unfold Law.avg
  have he (i : Fin 3) : nineLaw.weight i*nineCos i^2 =
      (17*nineCos i^2-4*nineCos i^3-16*nineCos i^4)/27 := by
    change nineWeight i*nineCos i^2=_
    unfold nineWeight
    ring
  simp_rw [he,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [nine_cos_square_sum,nine_cos_cube_sum,nine_cos_fourth_sum]
  norm_num

theorem claw_path_q9 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 9)
    (hr : b/(3*a)=(p:ℝ)/9) : WeightedUAM .claw .path a b := by
  apply claw_phase_lift .path a b ha p 9 (by decide) hc hr 3 nineLaw nineLabel
  · intro i; fin_cases i <;> decide
  · intro i h; fin_cases i <;> decide
  · intro v; fin_cases v
    · change nineLaw.avg (fun i=>Real.cos (0*nineAngle i))=1
      simp [nineLaw.avg_const]
    · change nineLaw.avg (fun i=>Real.cos (1*nineAngle i))=0
      simp only [one_mul,← nineCos_eq]
      exact nineLaw_cos
    · change nineLaw.avg (fun i=>Real.cos (2*nineAngle i))= -1/3
      simp_rw [Real.cos_two_mul,← nineCos_eq]
      rw [nineLaw.avg_sub,nineLaw.avg_smul,nineLaw.avg_const,nineLaw_square]
      norm_num

end
end ProductResonance
#print axioms ProductResonance.claw_path_q9
