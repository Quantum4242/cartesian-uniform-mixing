import BoundaryRobust

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 200000

/-- On the order-two boundary clock, the robust angle is an odd-index
multiple of pi times the reduced rate ratio. -/
theorem orderTwo_angle (k : ElementaryKind) (hk : Boundary k) (hd : clockDenom k=2)
    (a b t : ℝ) (ha : 0<a) (ht : 0<t)
    (p q : ℕ) (hq : 0<q) (hr : b/a=(p:ℝ)/(q:ℝ))
    (hc : Real.cos (a*t)=clockValue k) :
    ∃ n : ℕ, ¬2∣n ∧ b*t=((p*n:ℕ):ℝ)*Real.pi/q := by
  obtain ⟨n,_,hn,he⟩ := (boundary_positive_clock k hk _ (mul_pos ha ht)).mp hc
  rw [hd] at hn he
  refine ⟨n,hn,?_⟩
  have hq0 : (q:ℝ)≠0 := by positivity
  field_simp [ha.ne',hq0] at hr
  push_cast at he ⊢
  field_simp [hq0]
  linear_combination t*hr + (p:ℝ)*(he)

theorem parity_mul_odd (p n : ℕ) (hn : ¬2∣n) :
    (2:ℤ)∣((p*n:ℕ):ℤ) ↔ 2∣p := by
  have hn' : ¬(2:ℤ)∣(n:ℤ) := by exact_mod_cast hn
  constructor
  · intro h
    have h' : (2:ℤ)∣(p:ℤ)*(n:ℤ) := by exact_mod_cast h
    rcases (show Prime (2:ℤ) by norm_num).dvd_mul.mp h' with h|h
    · exact_mod_cast h
    · contradiction
  · intro h
    exact_mod_cast dvd_mul_of_dvd_left h n

/-- Clock index parity fixes the first harmonic for integral ratios. -/
theorem orderTwo_q1 (p n : ℕ) (hn : ¬2∣n) :
    Real.cos (((p*n:ℕ):ℝ)*Real.pi) = if 2∣p then 1 else -1 := by
  rw [show ((p*n:ℕ):ℝ)=(((p*n:ℕ):ℤ):ℝ) by push_cast; rfl,
    cos_pi_int_parity]
  simp only [parity_mul_odd p n hn]

theorem coprime_even_den_odd (p q : ℕ) (hc : Nat.Coprime p q) (he : 2∣q) : ¬2∣p := by
  intro hp
  have h := Nat.dvd_gcd hp he
  rw [hc.gcd_eq_one] at h
  omega

theorem orderTwo_q2 (p n : ℕ) (hp : ¬2∣p) (hn : ¬2∣n) :
    Real.cos (((p*n:ℕ):ℝ)*Real.pi/2)=0 := by
  have he := orderTwo_q1 p n hn
  simp only [hp,ite_false] at he
  rw [show ((p*n:ℕ):ℝ)*Real.pi=2*(((p*n:ℕ):ℝ)*Real.pi/2) by ring,Real.cos_two_mul] at he
  nlinarith

theorem orderTwo_q3 (p n : ℕ) (hn : ¬2∣n) :
    Real.cos (2*(((p*n:ℕ):ℝ)*Real.pi/3)) =
      (if 2∣p then 1 else -1)*Real.cos (((p*n:ℕ):ℝ)*Real.pi/3) := by
  let x := ((p*n:ℕ):ℝ)*Real.pi/3
  have hc : Real.cos (3*x)=(if 2∣p then 1 else -1) := by
    rw [show 3*x=((p*n:ℕ):ℝ)*Real.pi by dsimp [x]; ring]
    exact orderTwo_q1 p n hn
  have hs : Real.sin (3*x)=0 := by
    have h := Real.sin_sq_add_cos_sq (3*x)
    rw [hc] at h
    split at h <;> norm_num at h <;> nlinarith
  change Real.cos (2*x) = _
  rw [show 2*x=3*x-x by ring,Real.cos_sub,hc,hs,zero_mul,add_zero]

/-- All three forbidden denominator bounds follow from a single clock law.
No enumeration of numerators is needed. -/
theorem orderTwo_moment_obstruction (l : RobustKind) (p q N : ℕ)
    (hq : 0<q) (hcop : Nat.Coprime p q)
    (hsmall : q≤densityDegree l+momentDegree l)
    (L : Law (Fin N)) (x : Fin N → ℝ)
    (hangle : ∀ i, 0<L.weight i → ∃ n : ℕ, ¬2∣n ∧ x i=((p*n:ℕ):ℝ)*Real.pi/q)
    (hm : ∀ j : Mode l,L.avg (fun i=>Real.cos ((j.val:ℝ)*x i))=robustMoment l j) :
    False := by
  have hfirst : 1≤momentDegree l := by cases l <;> decide
  let j1 : Mode l := ⟨1,by omega⟩
  have h1 := hm j1
  change L.avg (fun i=>Real.cos (1*(x i)))=robustMoment l j1 at h1
  simp only [one_mul] at h1
  by_cases hq1 : q=1
  · subst q
    have he : L.avg (fun i=>Real.cos (x i)) =
        (if 2∣p then 1 else -1) := by
      rw [← L.avg_const (if 2∣p then (1:ℝ) else -1)]
      apply L.avg_congr_support
      intro i hi
      obtain ⟨n,hn,he⟩ := hangle i hi
      rw [he,Nat.cast_one,div_one]
      exact orderTwo_q1 p n hn
    rw [he] at h1
    cases l <;> by_cases h : 2∣p <;> norm_num [robustMoment,j1,h] at h1
  · cases l with
    | edge => simp [densityDegree,momentDegree] at hsmall; omega
    | triangle =>
      have hq2 : q=2 := by simp [densityDegree,momentDegree] at hsmall; omega
      subst q
      have hp := coprime_even_den_odd p 2 hcop (by decide)
      have he : L.avg (fun i=>Real.cos (x i))=0 := by
        rw [← L.avg_const 0]
        apply L.avg_congr_support
        intro i hi
        obtain ⟨n,hn,he⟩ := hangle i hi
        rw [he]
        exact orderTwo_q2 p n hp hn
      rw [he] at h1
      norm_num [robustMoment,j1] at h1
    | path =>
      let j2 : Mode .path := ⟨2,by decide⟩
      have h2 := hm j2
      change L.avg (fun i=>Real.cos (2*(x i)))=robustMoment .path j2 at h2
      norm_num [robustMoment,j2] at h2
      norm_num [robustMoment,j1] at h1
      simp [densityDegree,momentDegree] at hsmall
      have hs : q=2 ∨ q=3 ∨ q=4 := by omega
      rcases hs with rfl|rfl|rfl
      · have hp := coprime_even_den_odd p 2 hcop (by decide)
        have he : L.avg (fun i=>Real.cos (2*(x i)))= -1 := by
          rw [← L.avg_const (-1)]
          apply L.avg_congr_support
          intro i hi
          obtain ⟨n,hn,he⟩ := hangle i hi
          rw [he,Nat.cast_ofNat,Real.cos_two_mul,orderTwo_q2 p n hp hn]
          norm_num
        linarith
      · have he : L.avg (fun i=>Real.cos (2*(x i)))=
          (if 2∣p then 1 else -1)*L.avg (fun i=>Real.cos (x i)) := by
          rw [← L.avg_smul]
          apply L.avg_congr_support
          intro i hi
          obtain ⟨n,hn,he⟩ := hangle i hi
          rw [he]
          exact orderTwo_q3 p n hn
        rw [h1,mul_zero] at he
        linarith
      · have hp := coprime_even_den_odd p 4 hcop (by decide)
        have he : L.avg (fun i=>Real.cos (2*(x i)))=0 := by
          rw [← L.avg_const 0]
          apply L.avg_congr_support
          intro i hi
          obtain ⟨n,hn,he⟩ := hangle i hi
          rw [he,Nat.cast_ofNat,show 2*(((p*n:ℕ):ℝ)*Real.pi/4)=((p*n:ℕ):ℝ)*Real.pi/2 by ring]
          exact orderTwo_q2 p n hp hn
        linarith

theorem orderTwo_small_no (k : ElementaryKind) (hk : Boundary k) (hd : clockDenom k=2)
    (l : RobustKind) (a b : ℝ) (ha : 0<a) (p q : ℕ) (hq : 0<q)
    (hcop : Nat.Coprime p q) (hr : b/a=(p:ℝ)/(q:ℝ))
    (hsmall : q≤densityDegree l+momentDegree l) :
    ¬WeightedUAM k (robustKind l) a b := by
  intro hu
  obtain ⟨N,L,time,ht,hclock,hm⟩ := (boundary_robust_iff k hk l a b).mp hu
  exact orderTwo_moment_obstruction l p q N hq hcop hsmall L (fun i=>b*time i)
    (fun i hi=>orderTwo_angle k hk hd a b (time i) ha (ht i) p q hq hr (hclock i hi)) hm

theorem orderTwo_rational_iff (k : ElementaryKind) (hk : Boundary k) (hd : clockDenom k=2)
    (l : RobustKind) (a b : ℝ) (ha : 0<a) (p q : ℕ) (hq : 0<q)
    (hcop : Nat.Coprime p q) (hr : b/a=(p:ℝ)/(q:ℝ)) :
    WeightedUAM k (robustKind l) a b ↔ densityDegree l+momentDegree l<q := by
  constructor
  · intro h
    by_contra! hn
    exact orderTwo_small_no k hk hd l a b ha p q hq hcop hr hn h
  · exact boundary_robust_large_denominator k hk l a b ha p q hq hcop hr

end
end ProductResonance
#print axioms ProductResonance.orderTwo_rational_iff
