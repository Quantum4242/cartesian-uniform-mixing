import CyclePilotReal

noncomputable section
namespace CyclePilotGrid
open CyclePilotReal

/-- Any nonaliased angular step has a positive integer multiple in the closed
left half-plane. No density or equidistribution theorem is used. -/
theorem exists_nonpos_cos_multiple (θ : ℝ) (hθ : Real.cos θ ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ Real.cos ((k : ℝ) * θ) ≤ 0 := by
  let m : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  let r : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have hlo := Int.sub_floor_div_mul_nonneg (θ + Real.pi) Real.two_pi_pos
  have hhi := Int.sub_floor_div_mul_lt (θ + Real.pi) Real.two_pi_pos
  have hrlo : -Real.pi ≤ r := by dsimp [r, m]; linarith
  have hrhi : r < Real.pi := by dsimp [r, m]; linarith
  have hrne : r ≠ 0 := by
    intro h
    have he : θ = (m : ℝ) * (2 * Real.pi) := by dsimp [r] at h; linarith
    exact hθ (by rw [he, Real.cos_int_mul_two_pi])
  let s := |r|
  have hspos : 0 < s := abs_pos.mpr hrne
  have hsle : s ≤ Real.pi := abs_le.mpr ⟨hrlo, hrhi.le⟩
  let k : ℕ := ⌈(Real.pi / 2) / s⌉₊
  have harg : 0 < (Real.pi / 2) / s := div_pos (by positivity) hspos
  have hk : 0 < k := Nat.one_le_ceil_iff.mpr harg
  have hkl : Real.pi / 2 ≤ (k : ℝ) * s :=
    (div_le_iff₀ hspos).mp (Nat.le_ceil _)
  have hkh : (k : ℝ) * s ≤ Real.pi + Real.pi / 2 := by
    have ht := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one harg.le) hspos
    rw [add_mul, div_mul_cancel₀ _ hspos.ne', one_mul] at ht
    change (k : ℝ) * s < Real.pi / 2 + s at ht
    linarith
  have hc : Real.cos ((k : ℝ) * s) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hkl hkh
  refine ⟨k, hk, ?_⟩
  rw [show (k : ℝ) * θ = (k : ℝ) * r + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; dsimp [r]; ring, Real.cos_add_int_mul_two_pi]
  have he : Real.cos ((k : ℝ) * s) = Real.cos ((k : ℝ) * r) := by
    dsimp [s]
    by_cases h : 0 ≤ r
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.cos_neg]
  exact he ▸ hc

/-- A sample list of integer grid indices with one real weight per occurrence. -/
abbrev GridLaw := List (ℕ × ℝ)

def wsum (L : GridLaw) (f : ℕ → ℝ) : ℝ :=
  (L.map fun a => a.2 * f a.1).sum

private theorem wsum_add (L : GridLaw) (f g : ℕ → ℝ) :
    wsum L (fun n => f n + g n) = wsum L f + wsum L g := by
  induction L with
  | nil => simp [wsum]
  | cons a L ih =>
    change a.2 * (f a.1 + g a.1) + wsum L (fun n => f n + g n) =
      (a.2 * f a.1 + wsum L f) + (a.2 * g a.1 + wsum L g)
    rw [ih]
    ring

private theorem wsum_scale (L : GridLaw) (c : ℝ) (f : ℕ → ℝ) :
    wsum L (fun n => c * f n) = c * wsum L f := by
  unfold wsum
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro a ha
  ring

def expand (k : ℕ) (c : ℝ) (L : GridLaw) : GridLaw :=
  L.flatMap fun a => [(a.1,a.2), (a.1+k,c*a.2), (a.1+2*k,a.2)]

private theorem expand_length (L : GridLaw) (k : ℕ) (c : ℝ) :
    (expand k c L).length = 3 * L.length := by
  induction L with
  | nil => simp [expand]
  | cons a L ih =>
    simp only [expand, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem wsum_expand (L : GridLaw) (k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    wsum (expand k c L) f = wsum L (fun n => f n + c * f (n+k) + f (n+2*k)) := by
  induction L with
  | nil => simp [expand, wsum]
  | cons a L ih =>
    simp only [expand, List.flatMap_cons, wsum, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [ih]
    ring

private theorem expand_nonneg (L : GridLaw) (k : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hL : ∀ a ∈ L, 0 ≤ a.2) :
    ∀ a ∈ expand k c L, 0 ≤ a.2 := by
  intro a ha
  obtain ⟨b,hb,hmem⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact hL _ hb
  · exact mul_nonneg hc (hL _ hb)
  · exact hL b hb

private theorem cosine_three (x h : ℝ) :
    Real.cos x - 2 * Real.cos h * Real.cos (x+h) + Real.cos (x+2*h) = 0 := by
  have he : x+2*h = (x+h)+h := by ring
  rw [he, Real.cos_add (x+h), Real.cos_add x]
  have hs := Real.sin_sq_add_cos_sq h
  rw [Real.sin_add]
  nlinarith [congrArg (fun a => a * Real.cos x) hs]

def mode (δ ω a : ℝ) (n : ℕ) : ℝ := Real.cos (ω * (δ * (n : ℝ) + a))

private theorem mode_shift (δ ω a : ℝ) (n k : ℕ) :
    mode δ ω a (n+k) = mode δ ω (a+δ*(k:ℝ)) n := by
  unfold mode
  push_cast
  congr 1
  ring

/-- Positive unnormalized weights on an integer grid annihilate every listed
nonaliased cosine frequency at every real offset, by three-point convolution. -/
theorem grid_annihilator (δ : ℝ) (S : List PosFreq)
    (hna : ∀ ω ∈ S, Real.cos (δ * ω.val) ≠ 1) :
    ∃ L : GridLaw, L.length = 3^S.length ∧ (∀ a ∈ L, 0 ≤ a.2) ∧ 0 < wsum L (fun _ => 1) ∧
      ∀ ω ∈ S, ∀ a : ℝ, wsum L (mode δ ω.val a) = 0 := by
  induction S with
  | nil => exact ⟨[(0,1)], by simp, by simp, by simp [wsum], by simp⟩
  | cons ω S ih =>
    obtain ⟨L,hlen,hL,hm,hz⟩ := ih (fun v hv => hna v (List.mem_cons_of_mem ω hv))
    obtain ⟨k, hk, hc⟩ := exists_nonpos_cos_multiple (δ * ω.val) (hna ω (by simp))
    let c := -2 * Real.cos ((k : ℝ) * (δ * ω.val))
    have hc' : 0 ≤ c := by dsimp [c]; linarith
    refine ⟨expand k c L, ?_, expand_nonneg _ _ _ hc' hL, ?_, ?_⟩
    · rw [expand_length, hlen, List.length_cons, pow_succ]
      ring
    · rw [wsum_expand]
      change 0 < wsum L (fun _ => 1 + c * 1 + 1)
      rw [show (fun _ : ℕ => 1 + c * 1 + 1) = (fun _ => (2+c) * 1) by funext n; ring,
        wsum_scale]
      positivity
    · intro v hv a
      rw [wsum_expand]
      rcases List.mem_cons.mp hv with rfl | hv
      · have he : (fun n : ℕ => mode δ v.val a n + c * mode δ v.val a (n+k) +
            mode δ v.val a (n+2*k)) = (fun _ => 0) := by
          funext n
          unfold mode
          push_cast
          have h₁ : v.val * (δ * ((n:ℝ)+(k:ℝ)) + a) =
              v.val*(δ*(n:ℝ)+a) + (k:ℝ)*(δ*v.val) := by ring
          have h₂ : v.val * (δ * ((n:ℝ)+2*(k:ℝ)) + a) =
              v.val*(δ*(n:ℝ)+a) + 2*((k:ℝ)*(δ*v.val)) := by ring
          rw [h₁,h₂]
          dsimp [c]
          convert cosine_three (v.val*(δ*(n:ℝ)+a)) ((k:ℝ)*(δ*v.val)) using 1; ring
        rw [he]
        simp [wsum]
      · simp_rw [mode_shift]
        rw [wsum_add, wsum_add, wsum_scale, hz v hv, hz v hv, hz v hv]
        ring

private theorem poly_wsum (δ t₀ : ℝ) (L : GridLaw) (C : ℝ)
    (terms : List (ℝ × PosFreq))
    (hz : ∀ p ∈ terms, wsum L (mode δ p.2.val t₀) = 0) :
    wsum L (fun n => cosPoly C terms (δ*(n:ℝ)+t₀)) =
      C * wsum L (fun _ => 1) := by
  induction terms with
  | nil => simpa [cosPoly] using wsum_scale L C (fun _ => 1)
  | cons p terms ih =>
    have he : (fun n : ℕ => cosPoly C (p::terms) (δ*(n:ℝ)+t₀)) =
        (fun n => p.1 * mode δ p.2.val t₀ n + cosPoly C terms (δ*(n:ℝ)+t₀)) := by
      funext n
      simp only [cosPoly, mode, List.map_cons, List.sum_cons]
      ring
    rw [he, wsum_add, wsum_scale, hz p (by simp),
      ih (fun q hq => hz q (by simp [hq])), mul_zero, zero_add]

private theorem reweight_sum (L : GridLaw) (D f : ℕ → ℝ) (m : ℝ) :
    wsum (L.map fun a => (a.1, m⁻¹ * (a.2 * D a.1))) f =
      m⁻¹ * wsum L (fun n => D n * f n) := by
  unfold wsum
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro a ha
  simp
  ring

/-- Exact simultaneous positive-time grid readout for any raw finite cosine
density and density-observable products with known constant terms. -/
theorem finiteGridReadout {ι : Type*} (δ t₀ : ℝ) (hδ : 0 < δ) (ht₀ : 0 < t₀)
    (S : List PosFreq) (hna : ∀ ω ∈ S, Real.cos (δ*ω.val) ≠ 1)
    (density : ℝ → ℝ) (obs : ι → ℝ → ℝ) (C : ℝ) (target : ι → ℝ)
    (dterms : List (ℝ × PosFreq)) (oterms : ι → List (ℝ × PosFreq))
    (hc : 0 < C) (hd : ∀ t, 0 < t → 0 ≤ density t)
    (hD : ∀ t, density t = cosPoly C dterms t)
    (hO : ∀ j t, density t * obs j t = cosPoly (C * target j) (oterms j) t)
    (hdf : ∀ p ∈ dterms, p.2 ∈ S) (hof : ∀ j, ∀ p ∈ oterms j, p.2 ∈ S) :
    ∃ L : GridLaw, L.length = 3^S.length ∧ (∀ a ∈ L, 0 ≤ a.2 ∧ 0 < δ*(a.1:ℝ)+t₀) ∧
      wsum L (fun _ => 1) = 1 ∧
      ∀ j, wsum L (fun n => obs j (δ*(n:ℝ)+t₀)) = target j := by
  obtain ⟨L,hlen,hL,hm,hz⟩ := grid_annihilator δ S hna
  let τ (n : ℕ) := δ*(n:ℝ)+t₀
  have ht (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  let M := C * wsum L (fun _ => 1)
  have hM : 0 < M := mul_pos hc hm
  have hmass : wsum L (fun n => density (τ n)) = M := by
    simp_rw [hD, τ]
    exact poly_wsum δ t₀ L C dterms (fun p hp => hz p.2 (hdf p hp) t₀)
  have hobs (j : ι) :
      wsum L (fun n => density (τ n) * obs j (τ n)) = M * target j := by
    simp_rw [hO, τ]
    rw [poly_wsum δ t₀ L (C*target j) (oterms j) (fun p hp => hz p.2 (hof j p hp) t₀)]
    dsimp [M]
    ring
  refine ⟨L.map (fun a => (a.1, M⁻¹*(a.2*density (τ a.1)))), ?_, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hlen
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨mul_nonneg (inv_nonneg.mpr hM.le) (mul_nonneg (hL _ hb) (hd _ (ht _))), ht _⟩
  · rw [reweight_sum L (fun n => density (τ n)) (fun _ => 1) M]
    simp only [mul_one, hmass, inv_mul_cancel₀ hM.ne']
  · intro j
    change wsum (L.map fun a => (a.1, M⁻¹ * (a.2 * density (τ a.1))))
      (fun n => obs j (τ n)) = target j
    rw [reweight_sum L (fun n => density (τ n)) (fun n => obs j (τ n)) M,
      hobs, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

#print axioms exists_nonpos_cos_multiple
#print axioms grid_annihilator
#print axioms finiteGridReadout
end CyclePilotGrid

