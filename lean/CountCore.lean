import ReadoutBridge

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- The exact necessary count criterion at the common-time moment level.
Each premise is a concrete marginal or repeated-factor cosine moment. -/
theorem count_criterion_necessary
    (L : Law ι) (time : ι → ℝ) (e tr p q s : ℕ)
    (hE : 2 ≤ e → L.avg (fun i => (Real.cos (2*time i))^2)=0)
    (hT1 : 2 ≤ tr → L.avg (fun i => Real.cos (3*time i))= -1/2)
    (hT2 : 2 ≤ tr → L.avg (fun i => (Real.cos (3*time i))^2)=1/4)
    (hP1 : 2 ≤ p → L.avg (fun i => (Real.cos (Real.sqrt 2*time i))^2)=1/3)
    (hP2 : 2 ≤ p → L.avg (fun i => Real.cos (Real.sqrt 2*time i)*
      Real.cos (Real.sqrt 2*time i))=0)
    (hQ : 1 ≤ q → L.avg (fun i => Real.cos (4*time i))= -1)
    (hS1 : 1 ≤ s → L.avg (fun i => Real.cos (Real.sqrt 3*time i))= -1/2)
    (hS2 : 1 ≤ s → L.avg (fun i => (Real.cos (Real.sqrt 3*time i))^2)=1/4) :
    p ≤ 1 ∧
      ¬ ((1 ≤ q ∨ 2 ≤ e) ∧ 2 ≤ tr) ∧
      ¬ ((1 ≤ q ∨ 2 ≤ e) ∧ 1 ≤ s) ∧
      ¬ (2 ≤ tr ∧ 1 ≤ s) := by
  have hp : p ≤ 1 := by
    by_contra! hn
    exact repeated_path_impossible L time (hP1 hn) (hP2 hn)
  obtain ⟨i,hi⟩ := L.exists_pos
  have ha : (1 ≤ q ∨ 2 ≤ e) → Real.cos (4*time i) = -1 := by
    rintro (hq|he)
    · exact forced_complete_four L _ (hQ hq) i hi
    · exact repeated_edge_forces_clock L time (hE he) i hi
  have hb : 2 ≤ tr → Real.cos (3*time i) = -1/2 :=
    fun h => repeated_triangle_forces_clock L time (hT1 h) (hT2 h) i hi
  have hc : 1 ≤ s → Real.cos (Real.sqrt 3*time i) = -1/2 :=
    fun h => claw_forces_clock L _ (hS1 h) (hS2 h) i hi
  exact ⟨hp,active_clock_obstruction (time i) ha hb hc⟩

end
end ProductResonance
#print axioms ProductResonance.count_criterion_necessary


