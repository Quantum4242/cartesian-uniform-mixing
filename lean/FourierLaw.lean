import SamplingClock

open scoped BigOperators
namespace ProductResonance
set_option maxHeartbeats 1000000
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- A positivity-preserving change of sampling law. -/
def Law.reweight (L : Law ι) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hm : 0 < L.avg d) : Law ι where
  weight i := (L.weight i * d i) / L.avg d
  nonneg i := div_nonneg (mul_nonneg (L.nonneg i) (hd i)) hm.le
  total := by
    rw [← Finset.sum_div]
    exact div_self hm.ne'

theorem Law.reweight_avg (L : Law ι) (d f : ι → ℝ) (hd : ∀ i,0 ≤ d i)
    (hm : 0 < L.avg d) :
    (L.reweight d hd hm).avg f = L.avg (fun i => d i * f i) / L.avg d := by
  unfold Law.avg Law.reweight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (L.weight i*d i / L.avg d)*f i = (L.weight i*(d i*f i))/L.avg d
  ring

/-- Raw finite real cosine polynomial. Signed and duplicate frequencies are
allowed; evaluation of every coefficient is linear in the sampling law. -/
abbrev FourierPoly := List (ℝ × ℝ)

def fourierEval (P : FourierPoly) (t : ℝ) : ℝ :=
  (P.map fun p => p.1 * Real.cos (p.2*t)).sum

def fourierMoment (P : FourierPoly) (m : ℝ → ℝ) : ℝ :=
  (P.map fun p => p.1 * m p.2).sum

theorem avg_fourier (L : Law ι) (time : ι → ℝ) (P : FourierPoly) :
    L.avg (fun i => fourierEval P (time i)) =
      fourierMoment P (fun w => L.avg (fun i => Real.cos (w*time i))) := by
  induction P with
  | nil => simp [fourierEval,fourierMoment,Law.avg_const]
  | cons p P ih =>
    simp only [fourierEval,fourierMoment,List.map_cons,List.sum_cons] at ih ⊢
    rw [L.avg_add,L.avg_smul,ih]

def fourierPair (p q : ℝ × ℝ) : FourierPoly :=
  [(p.1*q.1/2,p.2+q.2),(p.1*q.1/2,p.2-q.2)]

def fourierProduct (P Q : FourierPoly) : FourierPoly :=
  P.flatMap (fun p => Q.flatMap (fourierPair p))

theorem fourierEval_append (P Q : FourierPoly) (t : ℝ) :
    fourierEval (P++Q) t = fourierEval P t + fourierEval Q t := by
  simp [fourierEval]

theorem fourierEval_pair (p q : ℝ × ℝ) (t : ℝ) :
    fourierEval (fourierPair p q) t =
      (p.1*Real.cos (p.2*t))*(q.1*Real.cos (q.2*t)) := by
  simp only [fourierEval,fourierPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  ring

theorem fourierEval_product (P Q : FourierPoly) (t : ℝ) :
    fourierEval (fourierProduct P Q) t = fourierEval P t * fourierEval Q t := by
  have hp (p : ℝ × ℝ) : fourierEval (Q.flatMap (fourierPair p)) t =
      (p.1*Real.cos (p.2*t))*fourierEval Q t := by
    induction Q with
    | nil => simp [fourierEval]
    | cons q Q ih =>
      rw [List.flatMap_cons,fourierEval_append,fourierEval_pair,ih]
      simp [fourierEval,mul_add]
  induction P with
  | nil => simp [fourierProduct,fourierEval]
  | cons p P ih =>
    rw [fourierProduct,List.flatMap_cons,fourierEval_append,hp,← fourierProduct,ih]
    simp [fourierEval,add_mul]

/-- Algebraic Fourier certificate implies exact finite physical sampling
whenever the underlying clock matches every mode of both the density
and the density-observable products. No convex limiting step remains. -/
theorem fourier_certificate (L : Law ι) (time : ι → ℝ) (P : FourierPoly)
    {ν : Type*} (Q : ν → FourierPoly) (m : ℝ → ℝ) (target : ν → ℝ)
    (hmass : 0 < fourierMoment P m)
    (hpos : ∀ i, 0 ≤ fourierEval P (time i))
    (hclock : ∀ R : FourierPoly, R = P ∨ (∃ j, R = fourierProduct P (Q j)) →
       ∀ p ∈ R, L.avg (fun i => Real.cos (p.2*time i)) = m p.2)
    (hco : ∀ j, fourierMoment (fourierProduct P (Q j)) m =
       fourierMoment P m * target j) :
    ∃ L' : Law ι, ∀ j, L'.avg (fun i => fourierEval (Q j) (time i)) = target j := by
  have he (R : FourierPoly) (hR : R = P ∨ (∃ j, R = fourierProduct P (Q j))) :
      L.avg (fun i => fourierEval R (time i)) = fourierMoment R m := by
    rw [avg_fourier]
    unfold fourierMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    change p.1 * L.avg (fun i => Real.cos (p.2*time i)) = p.1 * m p.2
    rw [hclock R hR p hp]
  have hp : 0 < L.avg (fun i => fourierEval P (time i)) := by
    rw [he P (Or.inl rfl)]; exact hmass
  refine ⟨L.reweight _ hpos hp,?_⟩
  intro j
  rw [Law.reweight_avg]
  simp_rw [← fourierEval_product]
  rw [he _ (Or.inr ⟨j,rfl⟩),he P (Or.inl rfl),hco]
  field_simp [hmass.ne']

theorem cosine_abs_freq (w t : ℝ) : Real.cos (|w| * t) = Real.cos (w*t) := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,Real.cos_neg]

/-- A finite Fourier certificate on the continuous line can be realized at
strictly positive actual times. Only modes in the certificate are needed. -/
theorem free_fourier_law (P : FourierPoly) {ν : Type*} (Q : ν → FourierPoly)
    (target : ν → ℝ) (S : List PosFreq)
    (hcover : ∀ R : FourierPoly, R = P ∨ (∃ j, R = fourierProduct P (Q j)) →
      ∀ p ∈ R, ∀ h : p.2 ≠ 0, (⟨|p.2|, abs_pos.mpr h⟩ : PosFreq) ∈ S)
    (hmass : 0 < fourierMoment P (fun w => if w=0 then 1 else 0))
    (hpos : ∀ t,0<t → 0 ≤ fourierEval P t)
    (hco : ∀ j, fourierMoment (fourierProduct P (Q j)) (fun w => if w=0 then 1 else 0) =
       fourierMoment P (fun w => if w=0 then 1 else 0)*target j) :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ),
      (∀ i,0<time i) ∧ ∀ j,L.avg (fun i => fourierEval (Q j) (time i)) = target j := by
  obtain ⟨n,L,time,ht,hS⟩ := free_clock_law S
  have hc (R : FourierPoly) (hR : R=P ∨ (∃ j,R=fourierProduct P (Q j)))
      (p : ℝ × ℝ) (hp : p∈R) :
      L.avg (fun i => Real.cos (p.2*time i)) = (if p.2=0 then 1 else 0) := by
    by_cases h : p.2=0
    · simp [h,L.avg_const]
    · rw [if_neg h]
      have he := hS ⟨|p.2|,abs_pos.mpr h⟩ (hcover R hR p hp h) 0
      simpa only [add_zero,cosine_abs_freq] using he
  obtain ⟨L',hL'⟩ := fourier_certificate L time P Q _ target hmass
    (fun i => hpos _ (ht i)) hc hco
  exact ⟨n,L',time,ht,hL'⟩

/-- Same finite certification on a positive arithmetic progression, with
aliasing phases evaluated exactly instead of assumed independent. -/
theorem modular_fourier_law (δ a : ℝ) (hd : 0<δ) (ha : 0<a)
    (P : FourierPoly) {ν : Type*} (Q : ν → FourierPoly) (target : ν → ℝ)
    (S : List PosFreq)
    (hcover : ∀ R : FourierPoly, R = P ∨ (∃ j, R = fourierProduct P (Q j)) →
      ∀ p ∈ R, ∀ h : p.2 ≠ 0, (⟨|p.2|,abs_pos.mpr h⟩ : PosFreq) ∈ S)
    (hmass : 0 < fourierMoment P (fun w => if Real.cos (δ*w)=1 then Real.cos (w*a) else 0))
    (hpos : ∀ t, 0<t → 0≤fourierEval P t)
    (hco : ∀ j, fourierMoment (fourierProduct P (Q j))
      (fun w => if Real.cos (δ*w)=1 then Real.cos (w*a) else 0) =
      fourierMoment P (fun w => if Real.cos (δ*w)=1 then Real.cos (w*a) else 0)*target j) :
    ∃ (n : ℕ) (L : Law (Fin n)) (index : Fin n → ℕ),
      ∀ j, L.avg (fun i => fourierEval (Q j) (δ*(index i:ℝ)+a)) = target j := by
  obtain ⟨n,L,index,hS⟩ := modular_clock_law δ a hd ha S
  let time (i : Fin n) := δ*(index i:ℝ)+a
  have ht (i : Fin n) : 0<time i := by dsimp [time]; positivity
  have hc (R : FourierPoly) (hR : R=P ∨ (∃ j,R=fourierProduct P (Q j)))
      (p : ℝ × ℝ) (hp : p∈R) :
      L.avg (fun i => Real.cos (p.2*time i)) =
      (if Real.cos (δ*p.2)=1 then Real.cos (p.2*a) else 0) := by
    by_cases h : p.2=0
    · simp [h,L.avg_const]
    · have he := hS ⟨|p.2|,abs_pos.mpr h⟩ (hcover R hR p hp h)
      simpa only [time,cosine_abs_freq,mul_comm δ |p.2|,mul_comm δ p.2] using he
  obtain ⟨L',hL'⟩ := fourier_certificate L time P Q _ target hmass
    (fun i => hpos _ (ht i)) hc hco
  exact ⟨n,L',index,hL'⟩

/-- Every finite family of Fourier certificates has a finite frequency list.
The list is explicitly obtained from the density and its products with
observables. No separate frequency-cover hypothesis is needed in applications. -/
theorem finite_fourier_cover (P : FourierPoly) {ν : Type*} [Fintype ν]
    (Q : ν → FourierPoly) : ∃ S : List PosFreq,
      ∀ R : FourierPoly, R = P ∨ (∃ j, R = fourierProduct P (Q j)) →
      ∀ p ∈ R, ∀ h : p.2 ≠ 0, (⟨|p.2|,abs_pos.mpr h⟩ : PosFreq) ∈ S := by
  classical
  let raw := P ++ Finset.univ.toList.flatMap (fun j => fourierProduct P (Q j))
  let S := raw.flatMap (fun p => if h : p.2 ≠ 0 then
      [ (⟨|p.2|,abs_pos.mpr h⟩ : PosFreq) ] else [])
  refine ⟨S,?_⟩
  intro R hR p hp hn
  apply List.mem_flatMap.mpr
  refine ⟨p,?_, by simp [hn]⟩
  rcases hR with rfl | ⟨j,rfl⟩
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,by simp,hp⟩)

end
end ProductResonance
#print axioms ProductResonance.Law.reweight_avg
#print axioms ProductResonance.fourierEval_product
#print axioms ProductResonance.fourier_certificate

#print axioms ProductResonance.free_fourier_law
#print axioms ProductResonance.modular_fourier_law

#print axioms ProductResonance.finite_fourier_cover
