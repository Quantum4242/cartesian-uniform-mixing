import FinalClassification

open scoped BigOperators Kronecker
namespace ProductResonance
noncomputable section

inductive ElementaryKind
  | edge | triangle | path | completeFour | square | claw
  deriving DecidableEq

abbrev kindVertex : ElementaryKind → Type
  | .edge => Fin 2
  | .triangle => Fin 3
  | .path => Fin 1 ⊕ Fin 2
  | .completeFour => Fin 4
  | .square => Fin 2 ⊕ Fin 2
  | .claw => Fin 1 ⊕ Fin 3

instance kindFintype (k : ElementaryKind) : Fintype (kindVertex k) :=
  match k with
  | .edge => inferInstanceAs (Fintype (Fin 2))
  | .triangle => inferInstanceAs (Fintype (Fin 3))
  | .path => inferInstanceAs (Fintype (Fin 1 ⊕ Fin 2))
  | .completeFour => inferInstanceAs (Fintype (Fin 4))
  | .square => inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))
  | .claw => inferInstanceAs (Fintype (Fin 1 ⊕ Fin 3))

instance kindNonempty (k : ElementaryKind) : Nonempty (kindVertex k) :=
  match k with
  | .edge => inferInstanceAs (Nonempty (Fin 2))
  | .triangle => inferInstanceAs (Nonempty (Fin 3))
  | .path => inferInstanceAs (Nonempty (Fin 1 ⊕ Fin 2))
  | .completeFour => inferInstanceAs (Nonempty (Fin 4))
  | .square => inferInstanceAs (Nonempty (Fin 2 ⊕ Fin 2))
  | .claw => inferInstanceAs (Nonempty (Fin 1 ⊕ Fin 3))

instance kindDecidableEq (k : ElementaryKind) : DecidableEq (kindVertex k) :=
  match k with
  | .edge => inferInstanceAs (DecidableEq (Fin 2))
  | .triangle => inferInstanceAs (DecidableEq (Fin 3))
  | .path => inferInstanceAs (DecidableEq (Fin 1 ⊕ Fin 2))
  | .completeFour => inferInstanceAs (DecidableEq (Fin 4))
  | .square => inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2))
  | .claw => inferInstanceAs (DecidableEq (Fin 1 ⊕ Fin 3))

def kindAdj : (k : ElementaryKind) → Matrix (kindVertex k) (kindVertex k) ℂ
  | .edge => completeAdj 2
  | .triangle => completeAdj 3
  | .path => bipartiteAdj 1 2
  | .completeFour => completeAdj 4
  | .square => bipartiteAdj 2 2
  | .claw => bipartiteAdj 1 3

def naturalFrequency : ElementaryKind → ℝ
  | .edge => 2
  | .triangle => 3
  | .path => Real.sqrt 2
  | .completeFour => 4
  | .square => 4
  | .claw => Real.sqrt 3

/-- Natural frequency rather than edge weight is the real parameter.
For the square this uses its doubled phase, with the same clock as K4. -/
def phaseReadout : (k : ElementaryKind) → ℝ → kindVertex k → kindVertex k → ℝ
  | .edge,t => completeReadout 2 (Real.cos t)
  | .triangle,t => completeReadout 3 (Real.cos t)
  | .path,t => bipartiteReadout 1 2 (Real.cos t)
  | .completeFour,t => completeReadout 4 (Real.cos t)
  | .square,t => bipartiteReadout 2 2 (Real.cos (t/2))
  | .claw,t => bipartiteReadout 1 3 (Real.cos t)

def weightedAdj (k : ElementaryKind) (ω : ℝ) :
    Matrix (kindVertex k) (kindVertex k) ℂ :=
  ((ω/naturalFrequency k:ℝ):ℂ) • kindAdj k

theorem naturalFrequency_pos (k : ElementaryKind) : 0<naturalFrequency k := by
  cases k <;> simp [naturalFrequency] <;> positivity

theorem physicalEvolution_scale {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (a t : ℝ) :
    physicalEvolution ((a:ℂ) • H) t = physicalEvolution H (a*t) := by
  unfold physicalEvolution
  rw [smul_smul,Complex.ofReal_mul]
  congr 2
  ring

theorem phase_physical (k : ElementaryKind) (ω t : ℝ) (x y : kindVertex k) :
    Complex.normSq (physicalEvolution (weightedAdj k ω) t x y) = phaseReadout k (ω*t) x y := by
  rw [weightedAdj,physicalEvolution_scale]
  cases k with
  | edge =>
    rw [kindAdj,complete_probability_readout 2 (by decide)]
    simp [naturalFrequency,phaseReadout]
    congr 2 <;> ring
  | triangle =>
    rw [kindAdj,complete_probability_readout 3 (by decide)]
    simp [naturalFrequency,phaseReadout]
    congr 2 <;> ring
  | path =>
    rw [kindAdj,bipartite_probability_readout 1 2 (by decide) (by decide)]
    simp [bipartiteRadius,naturalFrequency,phaseReadout]
    congr 2
    field_simp
  | completeFour =>
    rw [kindAdj,complete_probability_readout 4 (by decide)]
    simp [naturalFrequency,phaseReadout]
    congr 2 <;> ring
  | square =>
    rw [kindAdj,bipartite_probability_readout 2 2 (by decide) (by decide)]
    simp [bipartiteRadius,naturalFrequency,phaseReadout,show Real.sqrt 4=2 by norm_num]
    congr 2 <;> ring
  | claw =>
    rw [kindAdj,bipartite_probability_readout 1 3 (by decide) (by decide)]
    simp [bipartiteRadius,naturalFrequency,phaseReadout]
    congr 2
    field_simp

variable {ι : Type*} [Fintype ι]

theorem phase_rows (k : ElementaryKind) (time : ι → ℝ) :
    RowNormalized (fun i => phaseReadout k (time i)) := by
  cases k
  · exact completeReadout_row 2 _
  · exact completeReadout_row 3 _
  · exact bipartiteReadout_row 1 2 (by decide) (by decide) _
  · exact completeReadout_row 4 _
  · exact bipartiteReadout_row 2 2 (by decide) (by decide) _
  · exact bipartiteReadout_row 1 3 (by decide) (by decide) _

def weightedPairAdj (k l : ElementaryKind) (a b : ℝ) :
    Matrix (kindVertex k × kindVertex l) (kindVertex k × kindVertex l) ℂ :=
  weightedAdj k a ⊗ₖ (1 : Matrix (kindVertex l) _ ℂ) +
    (1 : Matrix (kindVertex k) _ ℂ) ⊗ₖ weightedAdj l b

theorem weighted_pair_physical_iff (L : Law ι) (time : ι → ℝ)
    (k l : ElementaryKind) (a b : ℝ) :
    Uniform L (fun i x y => Complex.normSq (physicalEvolution (weightedPairAdj k l a b) (time i) x y)) ↔
    Uniform L (productReadout (fun i => phaseReadout k (a*time i))
      (fun i => phaseReadout l (b*time i))) := by
  have hpoint (i : ι) (x y : kindVertex k × kindVertex l) :
      Complex.normSq (physicalEvolution (weightedPairAdj k l a b) (time i) x y) =
      productReadout (fun i => phaseReadout k (a*time i))
        (fun i => phaseReadout l (b*time i)) i x y := by
    rw [weightedPairAdj,physicalProbability_product,phase_physical,phase_physical]
    rfl
  simp_rw [hpoint]

/-- Existence of a positive finite actual sampling law, for actual weighted
adjacency matrices, not just a phase hull. -/
def WeightedUAM (k l : ElementaryKind) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
    Uniform L (fun i x y => Complex.normSq (physicalEvolution (weightedPairAdj k l a b) (time i) x y))

end
end ProductResonance
#print axioms ProductResonance.phase_physical
#print axioms ProductResonance.weighted_pair_physical_iff
