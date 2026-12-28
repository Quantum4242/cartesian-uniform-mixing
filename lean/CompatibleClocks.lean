import ClawClockLaw
import ElementaryMomentReadout

namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- All three elementary factors use a single common time law. -/
def elementaryTriple (time : ι → ℝ) :=
  productReadout (fun i => completeReadout 2 (Real.cos (2*time i)))
    (productReadout (fun i => completeReadout 3 (Real.cos (3*time i)))
      (fun i => bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time i))))

theorem gridA_uniform :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
      Uniform L (elementaryTriple time) ∧ ∀ i,Real.cos (4*time i) = -1 := by
  obtain ⟨n,L,index,hm⟩ := gridA_moments
  let time (i : Fin n) := Real.pi/2*(index i:ℝ)+Real.pi/4
  refine ⟨n,L,time,?_,elementary_moments_uniform L time hm,?_⟩
  · intro i; dsimp [time]; positivity
  · intro i
    rw [show 4*time i=Real.pi+(index i:ℝ)*(2*Real.pi) by dsimp [time]; ring,
      Real.cos_add_nat_mul_two_pi,Real.cos_pi]

theorem gridB_uniform :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
      Uniform L (elementaryTriple time) ∧ ∀ i,Real.cos (3*time i) = -1/2 := by
  obtain ⟨n,L,index,hm⟩ := gridB_moments
  let time (i : Fin n) := 2*Real.pi/3*(index i:ℝ)+2*Real.pi/9
  refine ⟨n,L,time,?_,elementary_moments_uniform L time hm,?_⟩
  · intro i; dsimp [time]; positivity
  · intro i
    rw [show 3*time i=2*Real.pi/3+(index i:ℝ)*(2*Real.pi) by dsimp [time]; ring,
      Real.cos_add_nat_mul_two_pi,cos_two_pi_over_three]

theorem gridC_uniform :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
      Uniform L (elementaryTriple time) ∧ ∀ i,Real.cos (Real.sqrt 3*time i) = -1/2 := by
  obtain ⟨n,L,index,hm⟩ := gridC_moments
  let time (i : Fin n) := 2*Real.pi/Real.sqrt 3*(index i:ℝ)+2*Real.pi/(3*Real.sqrt 3)
  refine ⟨n,L,time,?_,elementary_moments_uniform L time hm,?_⟩
  · intro i; dsimp [time]; positivity
  · intro i
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    rw [show Real.sqrt 3*time i=2*Real.pi/3+(index i:ℝ)*(2*Real.pi) by
      dsimp [time]; field_simp [hs]; ring,Real.cos_add_nat_mul_two_pi,cos_two_pi_over_three]

theorem compatible_clock_law (A B C : Prop)
    (hAB : ¬ (A ∧ B)) (hAC : ¬ (A ∧ C)) (hBC : ¬ (B ∧ C)) :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
      Uniform L (elementaryTriple time) ∧
      (A → ∀ i,Real.cos (4*time i)=-1) ∧
      (B → ∀ i,Real.cos (3*time i)=-1/2) ∧
      (C → ∀ i,Real.cos (Real.sqrt 3*time i)=-1/2) := by
  classical
  by_cases ha : A
  · obtain ⟨n,L,t,ht,hu,h⟩ := gridA_uniform
    exact ⟨n,L,t,ht,hu,fun _=>h,fun hb=>(hAB ⟨ha,hb⟩).elim,fun hc=>(hAC ⟨ha,hc⟩).elim⟩
  · by_cases hb : B
    · obtain ⟨n,L,t,ht,hu,h⟩ := gridB_uniform
      exact ⟨n,L,t,ht,hu,fun ha'=> (ha ha').elim,fun _=>h,fun hc=>(hBC ⟨hb,hc⟩).elim⟩
    · by_cases hc : C
      · obtain ⟨n,L,t,ht,hu,h⟩ := gridC_uniform
        exact ⟨n,L,t,ht,hu,fun ha'=>(ha ha').elim,fun hb'=>(hb hb').elim,fun _=>h⟩
      · obtain ⟨n,L,t,ht,hu⟩ := free_elementary_uniform
        exact ⟨n,L,t,ht,hu,fun ha'=>(ha ha').elim,fun hb'=>(hb hb').elim,fun hc'=>(hc hc').elim⟩

end
end ProductResonance
#print axioms ProductResonance.gridA_uniform
#print axioms ProductResonance.gridB_uniform
#print axioms ProductResonance.gridC_uniform
#print axioms ProductResonance.compatible_clock_law
