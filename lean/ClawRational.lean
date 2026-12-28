import BoundaryRational

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 300000

theorem claw_angle (a b t : ℝ) (ha : 0<a) (ht : 0<t)
    (p q : ℕ) (hq : 0<q) (hr : b/(3*a)=(p:ℝ)/(q:ℝ))
    (hc : Real.cos (a*t)= -1/2) :
    ∃ n : ℕ, ¬3∣n ∧ b*t=((p*n:ℕ):ℝ)*(2*Real.pi)/q := by
  obtain ⟨n,_,hn,he⟩ := (minus_half_positive_clock _ (mul_pos ha ht)).mp hc
  refine ⟨n,hn,?_⟩
  have hq0 : (q:ℝ)≠0 := by positivity
  field_simp [ha.ne',hq0] at hr
  push_cast
  field_simp [hq0]
  linear_combination t*hr + (3*(p:ℝ))*he

theorem coprime_three_mul (p q n : ℕ) (hc : Nat.Coprime p q)
    (hq : 3∣q) (hn : ¬3∣n) : ¬(3:ℤ)∣((p*n:ℕ):ℤ) := by
  have hp : ¬3∣p := by
    intro hp'
    have h := Nat.dvd_gcd hp' hq
    rw [hc.gcd_eq_one] at h
    omega
  intro h
  have h' : (3:ℤ)∣(p:ℤ)*(n:ℤ) := by exact_mod_cast h
  rcases (show Prime (3:ℤ) by norm_num).dvd_mul.mp h' with h|h
  · exact hp (by exact_mod_cast h)
  · exact hn (by exact_mod_cast h)

def clawAllowedDen (l : RobustKind) (q : ℕ) : Prop :=
  match l with
  | .edge => 2≤q ∧ q≠3
  | .triangle => 2≤q
  | .path => 4≤q ∧ q≠6

theorem claw_moment_obstruction (l : RobustKind) (p q N : ℕ)
    (hq : 0<q) (hcop : Nat.Coprime p q) (hbad : ¬clawAllowedDen l q)
    (L : Law (Fin N)) (x : Fin N → ℝ)
    (hangle : ∀ i, 0<L.weight i → ∃ n : ℕ, ¬3∣n ∧ x i=((p*n:ℕ):ℝ)*(2*Real.pi)/q)
    (hm : ∀ j : Mode l,L.avg (fun i=>Real.cos ((j.val:ℝ)*x i))=robustMoment l j) :
    False := by
  have hfirst : 1≤momentDegree l := by cases l <;> decide
  let j1 : Mode l := ⟨1,by omega⟩
  have h1 := hm j1
  change L.avg (fun i=>Real.cos (1*(x i)))=robustMoment l j1 at h1
  simp only [one_mul] at h1
  by_cases hq1 : q=1
  · subst q
    have he : L.avg (fun i=>Real.cos (x i))=1 := by
      rw [← L.avg_const 1]
      apply L.avg_congr_support
      intro i hi
      obtain ⟨n,hn,he⟩ := hangle i hi
      rw [he,Nat.cast_one,div_one]
      rw [show ((p*n:ℕ):ℝ)=(((p*n:ℕ):ℤ):ℝ) by push_cast; rfl,Real.cos_int_mul_two_pi]
    rw [he] at h1
    cases l <;> norm_num [robustMoment,j1] at h1
  · have hq3 (h : q=3) : L.avg (fun i=>Real.cos (x i))= -1/2 := by
      rw [← L.avg_const (-1/2)]
      apply L.avg_congr_support
      intro i hi
      obtain ⟨n,hn,he⟩ := hangle i hi
      have hp := coprime_three_mul p q n hcop (by omega) hn
      rw [he,h,Nat.cast_ofNat,show ((p*n:ℕ):ℝ)*(2*Real.pi)/3=(((p*n:ℕ):ℤ):ℝ)*(2*Real.pi/3) by push_cast; ring,
        cos_thirds_int]
      simp only [hp,ite_false]
    cases l with
    | triangle => simp [clawAllowedDen] at hbad; omega
    | edge =>
      have h : q=3 := by simp [clawAllowedDen] at hbad; omega
      rw [hq3 h] at h1
      norm_num [robustMoment,j1] at h1
    | path =>
      let j2 : Mode .path := ⟨2,by decide⟩
      have h2 := hm j2
      change L.avg (fun i=>Real.cos (2*(x i)))=robustMoment .path j2 at h2
      norm_num [robustMoment,j2] at h2
      norm_num [robustMoment,j1] at h1
      have hs : q=2 ∨ q=3 ∨ q=6 := by simp [clawAllowedDen] at hbad; omega
      rcases hs with h|h|h
      · have he : L.avg (fun i=>Real.cos (2*(x i)))=1 := by
          rw [← L.avg_const 1]
          apply L.avg_congr_support
          intro i hi
          obtain ⟨n,hn,he⟩ := hangle i hi
          rw [he,h,Nat.cast_ofNat,show 2*(((p*n:ℕ):ℝ)*(2*Real.pi)/2)=(((p*n:ℕ):ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
            Real.cos_int_mul_two_pi]
        linarith
      · linarith [hq3 h]
      · have he : L.avg (fun i=>Real.cos (2*(x i)))= -1/2 := by
          rw [← L.avg_const (-1/2)]
          apply L.avg_congr_support
          intro i hi
          obtain ⟨n,hn,he⟩ := hangle i hi
          have hp := coprime_three_mul p q n hcop (by omega) hn
          rw [he,h,Nat.cast_ofNat,show 2*(((p*n:ℕ):ℝ)*(2*Real.pi)/6)=(((p*n:ℕ):ℤ):ℝ)*(2*Real.pi/3) by push_cast; ring,
            cos_thirds_int]
          simp only [hp,ite_false]
        linarith

theorem claw_rational_necessary (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ)) (hu : WeightedUAM .claw (robustKind l) a b) :
    clawAllowedDen l q := by
  by_contra hn
  obtain ⟨N,L,time,ht,hclock,hm⟩ := (boundary_robust_iff .claw (by simp [Boundary]) l a b).mp hu
  exact claw_moment_obstruction l p q N hq hcop hn L (fun i=>b*time i)
    (fun i hi=>claw_angle a b (time i) ha (ht i) p q hq hr (by simpa [clockValue] using hclock i hi)) hm

/-- For the claw, the short alias criterion is q not dividing three
times a nonzero short harmonic. It covers every admissible denominator
except a bounded set; the numerator never requires separate enumeration. -/
theorem claw_rational_no_short_alias (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ))
    (hnr : ∀ v : ℕ, 0<v → v≤densityDegree l+momentDegree l → ¬q∣3*v) :
    WeightedUAM .claw (robustKind l) a b := by
  apply boundary_robust_no_short_alias .claw (by simp [Boundary]) l a b ha
  intro v hv hn z hz
  have hq0 : (q:ℝ)≠0 := by positivity
  have hr' := hr
  field_simp [ha.ne',hq0] at hr'
  field_simp [ha.ne'] at hz
  have hrel : (3:ℝ)*(p:ℝ)*(v:ℝ)=(q:ℝ)*(z:ℝ) := by
    apply (mul_left_cancel₀ ha.ne')
    linear_combination (q:ℝ)*hz - (v:ℝ)*hr'
  have hz' : (3:ℤ)*(p:ℤ)*v=(q:ℤ)*z := by exact_mod_cast hrel
  have hN : 3*p*v.natAbs=q*z.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hz'
  have hd : q∣p*(3*v.natAbs) := ⟨z.natAbs,by rw [← hN]; ring⟩
  have hv' : v.natAbs≤densityDegree l+momentDegree l := by
    rw [← Int.natCast_natAbs] at hv
    exact_mod_cast hv
  exact hnr v.natAbs (Int.natAbs_pos.mpr hn) hv'
    (hcop.symm.dvd_of_dvd_mul_left hd)

theorem claw_rational_large (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ))
    (hlarge : 3*(densityDegree l+momentDegree l)<q) :
    WeightedUAM .claw (robustKind l) a b := by
  apply claw_rational_no_short_alias l a b ha p q hq hcop hr
  intro v hv hv' hd
  have he := Nat.le_of_dvd (by omega : 0<3*v) hd
  omega

theorem claw_rational_coprime_three (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ)) (h3 : Nat.Coprime q 3)
    (hlarge : densityDegree l+momentDegree l<q) :
    WeightedUAM .claw (robustKind l) a b := by
  apply claw_rational_no_short_alias l a b ha p q hq hcop hr
  intro v hv hv' hd
  have he := Nat.le_of_dvd hv (h3.dvd_of_dvd_mul_left hd)
  omega

def clawExceptional (l : RobustKind) (q : ℕ) : Prop :=
  match l with
  | .edge => False
  | .triangle => q=2 ∨ q=3 ∨ q=6
  | .path => q=4 ∨ q=9 ∨ q=12

theorem claw_regular_short_alias (l : RobustKind) (q v : ℕ) (hq : 0<q)
    (ha : clawAllowedDen l q) (he : ¬clawExceptional l q)
    (hv : 0<v) (hv' : v≤densityDegree l+momentDegree l) : ¬q∣3*v := by
  intro h
  have hle := Nat.le_of_dvd (by omega : 0<3*v) h
  cases l <;> simp [densityDegree,momentDegree,clawAllowedDen,clawExceptional] at hv' ha he
  all_goals interval_cases v <;> interval_cases q <;> norm_num at ha <;> norm_num at he <;> norm_num at h

theorem claw_rational_regular (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/(3*a)=(p:ℝ)/(q:ℝ)) (hd : clawAllowedDen l q)
    (he : ¬clawExceptional l q) :
    WeightedUAM .claw (robustKind l) a b :=
  claw_rational_no_short_alias l a b ha p q hq hcop hr
    (fun v hv hv'=>claw_regular_short_alias l q v hq hd he hv hv')

end
end ProductResonance
#print axioms ProductResonance.claw_rational_necessary

#print axioms ProductResonance.claw_rational_no_short_alias
#print axioms ProductResonance.claw_rational_large
#print axioms ProductResonance.claw_rational_coprime_three

#print axioms ProductResonance.claw_rational_regular
