import MomentCore
import CyclePilotGrid
import Mathlib.Data.List.OfFn

open scoped BigOperators
namespace ProductResonance
noncomputable section

abbrev PosFreq := CyclePilotReal.PosFreq

theorem sum_fin_list_map {α : Type*} (T : List α) (f : α → ℝ) :
    (∑ i : Fin T.length, f (T.get i)) = (T.map f).sum := by
  rw [← List.sum_ofFn]
  simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]

/-- A positive finite real-time law annihilating a prescribed finite collection
of nonzero cosine frequencies, including every translate of each mode. -/
theorem free_clock_law (S : List PosFreq) :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ),
      (∀ i, 0 < time i) ∧
      ∀ w ∈ S, ∀ a : ℝ, L.avg (fun i => Real.cos (w.val * (time i+a))) = 0 := by
  obtain ⟨T,hT,ht,hz⟩ := CyclePilotReal.cosineAnnihilator S
  have hn : (T.length:ℝ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff_ne_nil.mpr hT).ne'
  let L : Law (Fin T.length) := {
    weight := fun _ => (T.length:ℝ)⁻¹
    nonneg := fun _ => by positivity
    total := by simp [nsmul_eq_mul,hn] }
  refine ⟨T.length,L,T.get,fun i => ht _ (List.get_mem T i),?_⟩
  intro w hw a
  change (∑ i : Fin T.length, (T.length:ℝ)⁻¹ * Real.cos (w.val*(T.get i+a))) = 0
  rw [← Finset.mul_sum, sum_fin_list_map T (fun t => Real.cos (w.val*(t+a))),hz w hw a,mul_zero]

theorem grid_cos_alias (δ a w : ℝ) (h : Real.cos (δ*w) = 1) (n : ℕ) :
    Real.cos (w*(δ*(n:ℝ)+a)) = Real.cos (w*a) := by
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  have he : w*(δ*(n:ℝ)+a) = w*a+((k*(n:ℤ):ℤ):ℝ)*(2*Real.pi) := by
    push_cast
    rw [mul_assoc (k:ℝ) (n:ℝ),mul_comm (n:ℝ) (2*Real.pi),← mul_assoc, hk]
    ring
  rw [he,Real.cos_add_int_mul_two_pi]

/-- Exact discrete-time clock law for a finite frequency set. All aliasing
frequencies are retained with their initial phases, all other frequencies
are annihilated. This includes arbitrary irrational and rational grids. -/
theorem modular_clock_law (δ a : ℝ) (hd : 0 < δ) (ha : 0 < a)
    (S : List PosFreq) :
    ∃ (m : ℕ) (L : Law (Fin m)) (index : Fin m → ℕ),
      ∀ w ∈ S, L.avg (fun i => Real.cos (w.val*(δ*(index i:ℝ)+a))) =
        if Real.cos (δ*w.val) = 1 then Real.cos (w.val*a) else 0 := by
  classical
  let T := S.filter (fun w => Real.cos (δ*w.val) ≠ 1)
  have hT : ∀ w ∈ T, Real.cos (δ*w.val) ≠ 1 := by
    intro w hw
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  obtain ⟨G,_,hG,hm,hz⟩ := CyclePilotGrid.grid_annihilator δ T hT
  let M := CyclePilotGrid.wsum G (fun _ => 1)
  let L : Law (Fin G.length) := {
    weight := fun i => M⁻¹*(G.get i).2
    nonneg := fun i => mul_nonneg (inv_nonneg.mpr hm.le) (hG _ (List.get_mem G i))
    total := by
      rw [← Finset.mul_sum,sum_fin_list_map]
      have hM : (G.map Prod.snd).sum = M := by simp [M,CyclePilotGrid.wsum]
      rw [hM,inv_mul_cancel₀ hm.ne'] }
  refine ⟨G.length,L,fun i => (G.get i).1,?_⟩
  intro w hw
  by_cases h : Real.cos (δ*w.val)=1
  · rw [if_pos h]
    simp_rw [grid_cos_alias δ a w.val h]
    exact L.avg_const _
  · rw [if_neg h]
    have hmem : w ∈ T := List.mem_filter.mpr ⟨hw,by simpa using h⟩
    have hh := hz w hmem a
    change (∑ i : Fin G.length,M⁻¹ * (G.get i).2 *
      Real.cos (w.val*(δ*((G.get i).1:ℝ)+a))) = 0
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,sum_fin_list_map G (fun v => v.2 * Real.cos (w.val*(δ*(v.1:ℝ)+a)))]
    change M⁻¹ * CyclePilotGrid.wsum G (CyclePilotGrid.mode δ w.val a) = 0
    rw [hh,mul_zero]

end
end ProductResonance
#print axioms ProductResonance.free_clock_law
#print axioms ProductResonance.modular_clock_law
