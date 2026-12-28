import ClawPhaseLift

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 250000

def triangle2Law : Law (Fin 2) :=
  ⟨![1/4,3/4],by intro i; fin_cases i <;> norm_num,
   by norm_num [Fin.sum_univ_succ]⟩

def path4Law : Law (Fin 3) :=
  ⟨![1/6,2/3,1/6],by intro i; fin_cases i <;> norm_num,
   by norm_num [Fin.sum_univ_succ]⟩

def path12Law : Law (Fin 4) :=
  ⟨![1/12,5/12,5/12,1/12],by intro i; fin_cases i <;> norm_num,
   by norm_num [Fin.sum_univ_succ]⟩

theorem claw_triangle_q2 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 2)
    (hr : b/(3*a)=(p:ℝ)/2) : WeightedUAM .claw .triangle a b := by
  apply claw_phase_lift .triangle a b ha p 2 (by decide) hc hr 2 triangle2Law (fun i=>i.val)
  · intro i; exact i.isLt
  · intro i h; omega
  · intro v; fin_cases v <;>
      norm_num [triangle2Law,Law.avg,Fin.sum_univ_succ,robustMoment]

theorem claw_triangle_q3 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 3)
    (hr : b/(3*a)=(p:ℝ)/3) : WeightedUAM .claw .triangle a b := by
  let L : Law (Fin 1) := ⟨fun _=>1,fun _=>by norm_num,by simp⟩
  apply claw_phase_lift .triangle a b ha p 3 (by decide) hc hr 1 L (fun _=>1)
  · intro i; decide
  · intro i h; decide
  · intro v; fin_cases v <;> norm_num [L,Law.avg,robustMoment,cos_two_pi_over_three]

theorem claw_triangle_q6 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 6)
    (hr : b/(3*a)=(p:ℝ)/6) : WeightedUAM .claw .triangle a b := by
  let L : Law (Fin 1) := ⟨fun _=>1,fun _=>by norm_num,by simp⟩
  apply claw_phase_lift .triangle a b ha p 6 (by decide) hc hr 1 L (fun _=>2)
  · intro i; decide
  · intro i h; decide
  · intro v; fin_cases v <;> norm_num [L,Law.avg,robustMoment]
    rw [show 2*(2*Real.pi)/6=2*Real.pi/3 by ring,cos_two_pi_over_three]
    norm_num

theorem claw_path_q4 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 4)
    (hr : b/(3*a)=(p:ℝ)/4) : WeightedUAM .claw .path a b := by
  apply claw_phase_lift .path a b ha p 4 (by decide) hc hr 3 path4Law (fun i=>i.val)
  · intro i; have := i.isLt; omega
  · intro i h; omega
  · intro v; fin_cases v <;>
      norm_num [path4Law,Law.avg,Fin.sum_univ_succ,robustMoment]
    · rw [show 2*Real.pi/4=Real.pi/2 by ring,Real.cos_pi_div_two,
        show 2*(2*Real.pi)/4=Real.pi by ring,Real.cos_pi]
      norm_num
    · rw [show 2*(2*Real.pi/4)=Real.pi by ring,Real.cos_pi,
        show 2*(2*(2*Real.pi)/4)=2*Real.pi by ring,Real.cos_two_pi]
      norm_num

theorem claw_path_q12 (a b : ℝ) (ha : 0<a) (p : ℕ) (hc : Nat.Coprime p 12)
    (hr : b/(3*a)=(p:ℝ)/12) : WeightedUAM .claw .path a b := by
  apply claw_phase_lift .path a b ha p 12 (by decide) hc hr 4 path12Law ![1,2,4,5]
  · intro i; fin_cases i <;> decide
  · intro i h; fin_cases i <;> decide
  · intro v; fin_cases v <;> norm_num [path12Law,Law.avg,Fin.sum_univ_succ,robustMoment]
    · rw [show 2*Real.pi/12=Real.pi/6 by ring,
          show 2*(2*Real.pi)/12=Real.pi/3 by ring,
          show 4*(2*Real.pi)/12=2*Real.pi/3 by ring,
          show 5*(2*Real.pi)/12=Real.pi-Real.pi/6 by ring,
          Real.cos_pi_sub,Real.cos_pi_div_three,cos_two_pi_over_three]
      ring
    · rw [show 2*(2*Real.pi/12)=Real.pi/3 by ring,
          show 2*(2*(2*Real.pi)/12)=2*Real.pi/3 by ring,
          show 2*(4*(2*Real.pi)/12)=2*Real.pi-2*Real.pi/3 by ring,
          show 2*(5*(2*Real.pi)/12)=2*Real.pi-Real.pi/3 by ring,
          Real.cos_two_pi_sub,Real.cos_two_pi_sub,
          Real.cos_pi_div_three,cos_two_pi_over_three]
      norm_num

end
end ProductResonance
#print axioms ProductResonance.claw_triangle_q2
#print axioms ProductResonance.claw_triangle_q3
#print axioms ProductResonance.claw_triangle_q6
#print axioms ProductResonance.claw_path_q4
#print axioms ProductResonance.claw_path_q12
