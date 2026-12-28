import RobustPairFourier
import RobustMomentNecessity
import Mathlib.Data.Nat.GCD.Basic

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 800000

/-- A frequency relation for a reduced rational ratio forces the numerator
to divide the first coordinate and the denominator to divide the second. -/
theorem reduced_relation_divisibility (a b : ℝ) (ha : a≠0)
    (p q : ℕ) (hq : 0<q) (hc : Nat.Coprime p q)
    (hr : b/a=(p:ℝ)/(q:ℝ)) (v : ℤ×ℤ) (hz : freqAB a b v=0) :
    p∣v.1.natAbs ∧ q∣v.2.natAbs := by
  have hq0 : (q:ℝ)≠0 := by positivity
  have h1 : b*(q:ℝ)=a*(p:ℝ) := by field_simp [ha,hq0] at hr; linarith
  have hv : (q:ℝ)*(v.1:ℝ) = -(p:ℝ)*(v.2:ℝ) := by
    change (v.1:ℝ)*a+(v.2:ℝ)*b=0 at hz
    apply (mul_left_cancel₀ ha)
    linear_combination (q:ℝ)*hz - (v.2:ℝ)*h1
  have hz' : (q:ℤ)*v.1= -(p:ℤ)*v.2 := by exact_mod_cast hv
  have hN : q*v.1.natAbs=p*v.2.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hz'
  exact ⟨hc.dvd_of_dvd_mul_left ⟨v.2.natAbs,hN⟩,
    hc.symm.dvd_of_dvd_mul_left ⟨v.1.natAbs,hN.symm⟩⟩

/-- Outside the small finite rational resonance box every pair is UAM.
The theorem covers all positive weights with no enumeration of denominators. -/
theorem robust_pair_large_ratio (k l : RobustKind) (a b : ℝ) (ha : 0<a)
    (hb : 0<b) (p q : ℕ) (hp : 0<p) (hq : 0<q) (hc : Nat.Coprime p q)
    (hr : b/a=(p:ℝ)/(q:ℝ))
    (hlarge : densityDegree k+momentDegree k<p ∨ densityDegree l+momentDegree l<q) :
    WeightedUAM (robustKind k) (robustKind l) a b := by
  apply robust_pair_no_short_relation k l a b
  intro v h1 h2 hz
  obtain ⟨hd1,hd2⟩ := reduced_relation_divisibility a b ha.ne' p q hq hc hr v hz
  have h1' : v.1.natAbs≤densityDegree k+momentDegree k := by
    rw [← Int.natCast_natAbs] at h1
    exact_mod_cast h1
  have h2' : v.2.natAbs≤densityDegree l+momentDegree l := by
    rw [← Int.natCast_natAbs] at h2
    exact_mod_cast h2
  change (v.1:ℝ)*a+(v.2:ℝ)*b=0 at hz
  rcases hlarge with h|h
  · have he : v.1=0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd1 (h1'.trans_lt h))
    rw [he] at hz
    push_cast at hz
    have hh : (v.2:ℝ)=0 := (mul_eq_zero.mp (by linarith : (v.2:ℝ)*b=0)).resolve_right hb.ne'
    exact Prod.ext he (by exact_mod_cast hh)
  · have he : v.2=0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd2 (h2'.trans_lt h))
    rw [he] at hz
    push_cast at hz
    have hh : (v.1:ℝ)=0 := (mul_eq_zero.mp (by linarith : (v.1:ℝ)*a=0)).resolve_right ha.ne'
    exact Prod.ext (by exact_mod_cast hh) he

end
end ProductResonance
#print axioms ProductResonance.reduced_relation_divisibility
#print axioms ProductResonance.robust_pair_large_ratio
