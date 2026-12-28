import ModularElementaryLaw

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 800000

theorem sqrt_six_irrational : Irrational (Real.sqrt 6) := by
  rw [irrational_sqrt_ofNat_iff]
  rintro ⟨n,hn⟩
  by_cases h : n≤2
  · have he := Nat.mul_le_mul h h
    omega
  · have h3 : 3≤n := by omega
    have he := Nat.mul_le_mul h3 h3
    omega

/-- The only rational relation between 1, √2, √3 is trivial. -/
theorem freq12_sqrt3_independent (a b k : ℤ)
    (h : (a:ℝ)+(b:ℝ)*Real.sqrt 2=(k:ℝ)*Real.sqrt 3) :
    a=0 ∧ b=0 ∧ k=0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : freq12 (a^2+2*b^2-3*k^2,2*a*b)=0 := by
    change ((a^2+2*b^2-3*k^2:ℤ):ℝ) + ((2*a*b:ℤ):ℝ)*Real.sqrt 2 = 0
    push_cast
    have he := congrArg (fun x : ℝ => x^2) h
    nlinarith [he,congrArg (fun x : ℝ => (b:ℝ)^2*x) hs2,
      congrArg (fun x : ℝ => (k:ℝ)^2*x) hs3]
  have hv := (freq12_zero_iff _).mp hz
  have hv2 := congrArg Prod.snd hv
  change 2*a*b=0 at hv2
  have hab : a=0 ∨ b=0 := by
    have he : (2:ℤ)*a=0 ∨ b=0 := mul_eq_zero.mp hv2
    rcases he with he|he
    · left; exact (mul_eq_zero.mp he).resolve_left (by decide)
    · exact Or.inr he
  have hk : k=0 := by
    by_contra hn
    rcases hab with ha|hb
    · have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
        norm_num
      apply sqrt_six_irrational.ne_rational (2*b) k
      apply (eq_div_iff (by exact_mod_cast hn)).mpr
      rw [hs6]
      rw [ha] at h
      push_cast at h ⊢
      have he := congrArg (fun x : ℝ => Real.sqrt 2*x) h
      nlinarith [he,congrArg (fun x : ℝ => (b:ℝ)*x) hs2]
    · have hs3i : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
      apply hs3i.ne_rational a k
      apply (eq_div_iff (by exact_mod_cast hn)).mpr
      rw [hb] at h
      push_cast at h
      linarith
  rw [hk] at h
  have hz' : freq12 (a,b)=0 := by simpa [freq12] using h
  have hv' := (freq12_zero_iff _).mp hz'
  exact ⟨congrArg Prod.fst hv',congrArg Prod.snd hv',hk⟩

theorem claw_grid_alias (v : ℤ × ℤ) :
    Real.cos ((2*Real.pi/Real.sqrt 3)*freq12 v)=1 ↔ v=0 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have he : freq12 v=(k:ℝ)*Real.sqrt 3 := by
      apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero))
      field_simp [hs] at hk ⊢
      linarith
    change (v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2=(k:ℝ)*Real.sqrt 3 at he
    obtain ⟨ha,hb,_⟩ := freq12_sqrt3_independent v.1 v.2 k he
    exact Prod.ext ha hb
  · rintro rfl
    simp

theorem claw_grid_map (v : ℤ × ℤ) :
    (if Real.cos ((2*Real.pi/Real.sqrt 3)*freq12 v)=1 then
       Real.cos (freq12 v*(2*Real.pi/(3*Real.sqrt 3))) else 0) =
      if v=0 then 1 else 0 := by
  simp only [claw_grid_alias]
  split
  · rename_i h
    subst v
    simp
  · rfl

theorem gridC_moments :
    ∃ (n : ℕ) (L : Law (Fin n)) (index : Fin n → ℕ), ∀ j : MomentIndex,
      L.avg (fun i =>
        Real.cos (2*(j.1.val:ℝ)*(2*Real.pi/Real.sqrt 3*(index i:ℝ)+2*Real.pi/(3*Real.sqrt 3))) *
        Real.cos (3*(j.2.1.val:ℝ)*(2*Real.pi/Real.sqrt 3*(index i:ℝ)+2*Real.pi/(3*Real.sqrt 3))) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*(2*Real.pi/Real.sqrt 3*(index i:ℝ)+2*Real.pi/(3*Real.sqrt 3)))) =
      target12 j :=
  grid_elementary_moments _ _ (by positivity) (by positivity)
    (fun v => if v=0 then 1 else 0) claw_grid_map
    (by rw [density12_ct]; norm_num)
    (by intro j; rw [density12_ct,one_mul,density12_moments])

end
end ProductResonance
#print axioms ProductResonance.freq12_sqrt3_independent
#print axioms ProductResonance.gridC_moments
