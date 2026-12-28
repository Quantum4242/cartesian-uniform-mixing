import WeightedSemantics
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι]

def Boundary (k : ElementaryKind) : Prop :=
  k=.completeFour ∨ k=.square ∨ k=.claw

def clockDenom (k : ElementaryKind) : ℕ := if k=.claw then 3 else 2

def clockValue (k : ElementaryKind) : ℝ := if k=.claw then -1/2 else -1

theorem clockDenom_pos (k : ElementaryKind) : 0<clockDenom k := by
  cases k <;> decide

theorem boundary_uniform_clock (k : ElementaryKind) (hk : Boundary k)
    (L : Law ι) (time : ι → ℝ)
    (hu : Uniform L (fun i => phaseReadout k (time i)))
    (i : ι) (hi : 0<L.weight i) : Real.cos (time i)=clockValue k := by
  cases k with
  | edge | triangle | path => simp [Boundary] at hk
  | completeFour =>
    have hm := (completeReadout_moment 4 (by decide) L _).mp hu
    norm_num at hm
    simpa [clockValue] using forced_complete_four L time hm i hi
  | square =>
    change Uniform L (fun i => bipartiteReadout 2 2 (Real.cos (time i/2))) at hu
    have hs := (bipartite_moments 2 2 (by decide) (by decide) L
      (fun i => Real.cos (time i/2)) hu).1
    norm_num at hs
    have hz := L.zero_on_support (fun i => Real.cos (time i/2)^2)
      (fun i => sq_nonneg _) hs i hi
    rw [show time i=2*(time i/2) by ring,Real.cos_two_mul]
    simp [clockValue,hz]
  | claw =>
    change Uniform L (fun i => bipartiteReadout 1 3 (Real.cos (time i))) at hu
    obtain ⟨hs,_,hm⟩ := bipartite_moments 1 3 (by decide) (by decide) L
      (fun i => Real.cos (time i)) hu
    have he := hm (by decide)
    norm_num at hs he
    have hmean : L.avg (fun k => Real.cos (time k)) = -1/2 := by linarith
    simpa [clockValue] using claw_forces_clock L time hmean hs i hi

theorem boundary_clock_uniform (k : ElementaryKind) (hk : Boundary k) (t : ℝ)
    (h : Real.cos t=clockValue k) (x y : kindVertex k) :
    phaseReadout k t x y = 1/(Fintype.card (kindVertex k):ℝ) := by
  cases k with
  | edge | triangle | path => simp [Boundary] at hk
  | completeFour =>
    simp [clockValue] at h
    change completeReadout 4 (Real.cos t) x y=1/4
    rw [h]
    linarith [complete_four_instant x y]
  | square =>
    have he : Real.cos (t/2)=0 := by
      simp [clockValue] at h
      rw [show t=2*(t/2) by ring,Real.cos_two_mul] at h
      nlinarith
    change bipartiteReadout 2 2 (Real.cos (t/2)) x y=1/4
    rw [he]
    linarith [square_instant x y]
  | claw =>
    simp [clockValue] at h
    change bipartiteReadout 1 3 (Real.cos t) x y=1/4
    rw [h]
    linarith [claw_instant x y]

/-- Both boundary targets must be attained at the same actual observation.
Conversely a single common clock observation is a valid sampling law. -/
theorem boundary_pair_clock_iff (k l : ElementaryKind) (hk : Boundary k) (hl : Boundary l)
    (a b : ℝ) :
    WeightedUAM k l a b ↔ ∃ t : ℝ, 0<t ∧
      Real.cos (a*t)=clockValue k ∧ Real.cos (b*t)=clockValue l := by
  constructor
  · rintro ⟨n,L,time,ht,hu⟩
    have h := (weighted_pair_physical_iff L time k l a b).mp hu
    have h1 := productUniform_left L _ _ (phase_rows l _) h
    have h2 := productUniform_right L _ _ (phase_rows k _) h
    obtain ⟨i,hi⟩ := L.exists_pos
    exact ⟨time i,ht i,boundary_uniform_clock k hk L _ h1 i hi,
      boundary_uniform_clock l hl L _ h2 i hi⟩
  · rintro ⟨t,ht,h1,h2⟩
    let L : Law (Fin 1) := ⟨fun _=>1,fun _=>by norm_num,by simp⟩
    refine ⟨1,L,fun _=>t,fun _=>ht,?_⟩
    apply (weighted_pair_physical_iff L _ k l a b).mpr
    intro x y
    simp only [productReadout,boundary_clock_uniform k hk _ h1,
      boundary_clock_uniform l hl _ h2,L.avg_const,Fintype.card_prod,Nat.cast_mul]
    ring

theorem minus_one_positive_clock (t : ℝ) (ht : 0<t) :
    Real.cos t = -1 ↔ ∃ n : ℕ, 0<n ∧ ¬2∣n ∧ t=2*(n:ℝ)*Real.pi/2 := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := negative_one_integer_clock t h
    have hjpos : 0<(j:ℝ) := by
      by_contra! hn
      have hh := mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le
      linarith
    have hp : 0<j := by exact_mod_cast hjpos
    lift j to ℕ using hp.le
    refine ⟨j,by exact_mod_cast hp,?_,?_⟩
    · intro hdiv
      have hi : (2:ℤ)∣(j:ℤ) := by exact_mod_cast hdiv
      omega
    · rw [he]
      push_cast
      ring
  · rintro ⟨n,hn,hd,he⟩
    have hi : ¬ (2:ℤ)∣(n:ℤ) := by exact_mod_cast hd
    rw [he,show 2*(n:ℝ)*Real.pi/2=((n:ℤ):ℝ)*Real.pi by push_cast; ring,
      cos_pi_int_parity,if_neg hi]

theorem minus_half_positive_clock (t : ℝ) (ht : 0<t) :
    Real.cos t = -1/2 ↔ ∃ n : ℕ, 0<n ∧ ¬3∣n ∧ t=2*(n:ℝ)*Real.pi/3 := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := negative_half_integer_clock t h
    have hjpos : 0<(j:ℝ) := by
      by_contra! hn
      have hh := mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le
      linarith
    have hp : 0<j := by exact_mod_cast hjpos
    lift j to ℕ using hp.le
    refine ⟨j,by exact_mod_cast hp,?_,?_⟩
    · intro hdiv
      have hi : (3:ℤ)∣(j:ℤ) := by exact_mod_cast hdiv
      omega
    · simpa using he
  · rintro ⟨n,hn,hd,he⟩
    have hi : ¬ (3:ℤ)∣(n:ℤ) := by exact_mod_cast hd
    rw [he,show 2*(n:ℝ)*Real.pi/3=((n:ℤ):ℝ)*(2*Real.pi/3) by push_cast; ring,
      cos_thirds_int,if_neg hi]

theorem boundary_positive_clock (k : ElementaryKind) (hk : Boundary k) (t : ℝ) (ht : 0<t) :
    Real.cos t=clockValue k ↔ ∃ n : ℕ, 0<n ∧ ¬clockDenom k∣n ∧
      t=2*(n:ℝ)*Real.pi/(clockDenom k:ℝ) := by
  cases k with
  | edge | triangle | path => simp [Boundary] at hk
  | completeFour | square =>
    simpa [clockValue,clockDenom] using minus_one_positive_clock t ht
  | claw => simpa [clockValue,clockDenom] using minus_half_positive_clock t ht

/-- Exact simultaneous-clock criterion: the scaled frequency ratio is a
ratio of positive, admissible clock indices. -/
theorem boundary_ratio_iff (k l : ElementaryKind) (hk : Boundary k) (hl : Boundary l)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    WeightedUAM k l a b ↔ ∃ p q : ℕ, 0<p ∧ 0<q ∧
      ¬clockDenom l∣p ∧ ¬clockDenom k∣q ∧
      b*(clockDenom l:ℝ)/(a*(clockDenom k:ℝ))=(p:ℝ)/(q:ℝ) := by
  have dk : (clockDenom k:ℝ)≠0 := by exact_mod_cast (clockDenom_pos k).ne'
  have dl : (clockDenom l:ℝ)≠0 := by exact_mod_cast (clockDenom_pos l).ne'
  rw [boundary_pair_clock_iff k l hk hl]
  constructor
  · rintro ⟨t,ht,h1,h2⟩
    obtain ⟨q,hq,hdq,hq'⟩ := (boundary_positive_clock k hk _ (mul_pos ha ht)).mp h1
    obtain ⟨p,hp,hdp,hp'⟩ := (boundary_positive_clock l hl _ (mul_pos hb ht)).mp h2
    have hq'' := (eq_div_iff dk).mp hq'
    have hp'' := (eq_div_iff dl).mp hp'
    refine ⟨p,q,hp,hq,hdp,hdq,?_⟩
    calc
      _ = (b*t*(clockDenom l:ℝ))/(a*t*(clockDenom k:ℝ)) := by
        field_simp [ha.ne',ht.ne',dk] <;> ring
      _ = _ := by
        rw [hq'',hp'']
        have hq0 : (q:ℝ)≠0 := by positivity
        field_simp [Real.pi_ne_zero,hq0]
  · rintro ⟨p,q,hp,hq,hdp,hdq,he⟩
    let t := 2*(q:ℝ)*Real.pi/(a*(clockDenom k:ℝ))
    have ht : 0<t := by dsimp [t]; positivity
    refine ⟨t,ht,?_,?_⟩
    · apply (boundary_positive_clock k hk _ (mul_pos ha ht)).mpr
      refine ⟨q,hq,hdq,?_⟩
      dsimp [t]; field_simp [ha.ne',dk] <;> ring
    · apply (boundary_positive_clock l hl _ (mul_pos hb ht)).mpr
      refine ⟨p,hp,hdp,?_⟩
      have hq0 : (q:ℝ)≠0 := by positivity
      have he' : b*(clockDenom l:ℝ)*(q:ℝ)=(p:ℝ)*(a*(clockDenom k:ℝ)) := by
        field_simp [ha.ne',dk,hq0] at he
        linarith [he]
      dsimp [t]
      field_simp [ha.ne',dk,dl]
      linear_combination he'

/-- Reduction to coprime numerator/denominator. No bounded search of ratios. -/
theorem boundary_reduced_ratio (k l : ElementaryKind) (hk : Boundary k) (hl : Boundary l)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hcop : Nat.Coprime p q)
    (he : b*(clockDenom l:ℝ)/(a*(clockDenom k:ℝ))=(p:ℝ)/(q:ℝ)) :
    WeightedUAM k l a b ↔ ¬clockDenom l∣p ∧ ¬clockDenom k∣q := by
  rw [boundary_ratio_iff k l hk hl a b ha hb]
  constructor
  · rintro ⟨p',q',hp',hq',hdp,hdq,he'⟩
    have heq : (p:ℝ)/(q:ℝ)=(p':ℝ)/(q':ℝ) := he.symm.trans he'
    have hq0 : (q:ℝ)≠0 := by positivity
    have hq'0 : (q':ℝ)≠0 := by positivity
    field_simp [hq0,hq'0] at heq
    have hN : p*q'=p'*q := by
      rw [mul_comm p' q]
      exact_mod_cast heq
    have hpD : p∣p' := hcop.dvd_of_dvd_mul_right ⟨q',hN.symm⟩
    have hqD : q∣q' := hcop.symm.dvd_of_dvd_mul_left ⟨p',by rw [hN,mul_comm]⟩
    exact ⟨fun h=>hdp (dvd_trans h hpD),fun h=>hdq (dvd_trans h hqD)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨p,q,hp,hq,h1,h2,he⟩

end
end ProductResonance
#print axioms ProductResonance.boundary_pair_clock_iff
#print axioms ProductResonance.boundary_ratio_iff
#print axioms ProductResonance.boundary_reduced_ratio
