import ClawRational

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 250000

/-- Every admissible phase residue is reached by a positive claw clock
index. The numerator is handled by modular inversion, not bounded search. -/
theorem claw_residue_reach (p q j : ℕ) (hq : 1<q) (hc : Nat.Coprime p q)
    (hj : j<q) (hj3 : 3∣q → ¬3∣j) :
    ∃ n : ℕ, 0<n ∧ ¬3∣n ∧ p*n%q=j := by
  obtain ⟨m,hm,hm'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hq
  let x := m*j
  have hx : p*x%q=j := by
    rw [show p*x=(p*m)*j by dsimp [x]; ring,Nat.mul_mod,hm',Nat.mod_eq_of_lt hj,one_mul,Nat.mod_eq_of_lt hj]
  have hshift (r : ℕ) : p*(x+q*r)%q=j := by
    rw [Nat.mul_add,Nat.add_mod,hx,show p*(q*r)=q*(p*r) by ring]
    simp [Nat.mod_eq_of_lt hj]
  by_cases h3 : 3∣q
  · have hx3 : ¬3∣x := by
      intro h
      have hd : 3∣p*x := dvd_mul_of_dvd_right h _
      have hmod := Nat.mod_mod_of_dvd (p*x) h3
      rw [hx,Nat.mod_eq_zero_of_dvd hd] at hmod
      exact hj3 h3 (Nat.dvd_of_mod_eq_zero hmod)
    exact ⟨x,by omega,hx3,hx⟩
  · by_cases hn : 3∣x+q
    · exact ⟨x+q*2,by omega,by omega,hshift 2⟩
    · exact ⟨x+q,by omega,hn,by simpa using hshift 1⟩

theorem claw_residue_cos (p q j n : ℕ) (hq : 0<q) (hn : p*n%q=j)
    (v : ℕ) : Real.cos ((v:ℝ)*(((p*n:ℕ):ℝ)*(2*Real.pi)/q)) =
      Real.cos ((v:ℝ)*((j:ℝ)*(2*Real.pi)/q)) := by
  have he : p*n=j+q*(p*n/q) := by have h := Nat.mod_add_div (p*n) q; rw [hn] at h; omega
  have hq0 : (q:ℝ)≠0 := by positivity
  rw [show (v:ℝ)*(((p*n:ℕ):ℝ)*(2*Real.pi)/q) =
      (v:ℝ)*((j:ℝ)*(2*Real.pi)/q)+((v*(p*n/q):ℕ):ℝ)*(2*Real.pi) by
      nth_rw 1 [he]; push_cast; field_simp [hq0],
    Real.cos_add_nat_mul_two_pi]

/-- Lift any exact finite residue phase law into actual positive
observation times of the weighted Cartesian Hamiltonian. -/
theorem claw_phase_lift (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 1<q) (hc : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ))
    (N : ℕ) (L : Law (Fin N)) (j : Fin N → ℕ)
    (hj : ∀ i,j i<q) (hj3 : ∀ i,3∣q → ¬3∣j i)
    (hm : ∀ v : Mode l,L.avg (fun i=>Real.cos ((v.val:ℝ)*((j i:ℝ)*(2*Real.pi)/q)))=robustMoment l v) :
    WeightedUAM .claw (robustKind l) a b := by
  choose n hn hn3 hnmod using fun i=>claw_residue_reach p q (j i) hq hc (hj i) (hj3 i)
  let time (i : Fin N) := 2*(n i:ℝ)*Real.pi/(3*a)
  have ht i : 0<time i := by
    have hp : 0<(n i:ℝ) := by exact_mod_cast hn i
    dsimp [time]; positivity
  apply (boundary_robust_iff .claw (by simp [Boundary]) l a b).mpr
  refine ⟨N,L,time,ht,?_,?_⟩
  · intro i _
    simp only [clockValue,ite_true]
    apply (minus_half_positive_clock _ (mul_pos ha (ht i))).mpr
    refine ⟨n i,hn i,hn3 i,?_⟩
    dsimp [time]
    field_simp [ha.ne']
  · intro v
    rw [← hm v]
    apply L.avg_congr_support
    intro i _
    have hq0 : (q:ℝ)≠0 := by positivity
    have hr' := hr
    field_simp [ha.ne',hq0] at hr'
    have hangle : b*time i=((p*n i:ℕ):ℝ)*(2*Real.pi)/q := by
      dsimp [time]; push_cast
      field_simp [ha.ne',hq0]
      linear_combination (n i:ℝ)*hr'
    rw [hangle]
    exact claw_residue_cos p q (j i) (n i) (by omega) (hnmod i) v.val

end
end ProductResonance
#print axioms ProductResonance.claw_phase_lift
