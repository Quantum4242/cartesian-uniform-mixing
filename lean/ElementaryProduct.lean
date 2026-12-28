import FactorMarginals
import BipartiteMoments

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Counts of edge, triangle, three-vertex path, complete-four, square, claw. -/
abbrev FactorIndex (e tr p q r s : ℕ) := Fin e ⊕ Fin tr ⊕ Fin p ⊕ Fin q ⊕ Fin r ⊕ Fin s
variable {e tr p q r s : ℕ}
abbrev FactorVertex : FactorIndex e tr p q r s → Type
  | .inl _ => Fin 2
  | .inr (.inl _) => Fin 3
  | .inr (.inr (.inl _)) => Fin 1 ⊕ Fin 2
  | .inr (.inr (.inr (.inl _))) => Fin 4
  | .inr (.inr (.inr (.inr (.inl _)))) => Fin 2 ⊕ Fin 2
  | .inr (.inr (.inr (.inr (.inr (_))))) => Fin 1 ⊕ Fin 3
instance factorFintype (j : FactorIndex e tr p q r s) : Fintype (FactorVertex j) :=
  match j with
  | .inl _ => inferInstanceAs (Fintype (Fin 2))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin 3))
  | .inr (.inr (.inl _)) => inferInstanceAs (Fintype (Fin 1 ⊕ Fin 2))
  | .inr (.inr (.inr (.inl _))) => inferInstanceAs (Fintype (Fin 4))
  | .inr (.inr (.inr (.inr (.inl _)))) => inferInstanceAs (Fintype (Fin 2 ⊕ Fin 2))
  | .inr (.inr (.inr (.inr (.inr (_))))) => inferInstanceAs (Fintype (Fin 1 ⊕ Fin 3))
instance factorNonempty (j : FactorIndex e tr p q r s) : Nonempty (FactorVertex j) :=
  match j with
  | .inl _ => inferInstanceAs (Nonempty (Fin 2))
  | .inr (.inl _) => inferInstanceAs (Nonempty (Fin 3))
  | .inr (.inr (.inl _)) => inferInstanceAs (Nonempty (Fin 1 ⊕ Fin 2))
  | .inr (.inr (.inr (.inl _))) => inferInstanceAs (Nonempty (Fin 4))
  | .inr (.inr (.inr (.inr (.inl _)))) => inferInstanceAs (Nonempty (Fin 2 ⊕ Fin 2))
  | .inr (.inr (.inr (.inr (.inr (_))))) => inferInstanceAs (Nonempty (Fin 1 ⊕ Fin 3))
instance factorDecidableEq (j : FactorIndex e tr p q r s) : DecidableEq (FactorVertex j) :=
  match j with
  | .inl _ => inferInstanceAs (DecidableEq (Fin 2))
  | .inr (.inl _) => inferInstanceAs (DecidableEq (Fin 3))
  | .inr (.inr (.inl _)) => inferInstanceAs (DecidableEq (Fin 1 ⊕ Fin 2))
  | .inr (.inr (.inr (.inl _))) => inferInstanceAs (DecidableEq (Fin 4))
  | .inr (.inr (.inr (.inr (.inl _)))) => inferInstanceAs (DecidableEq (Fin 2 ⊕ Fin 2))
  | .inr (.inr (.inr (.inr (.inr (_))))) => inferInstanceAs (DecidableEq (Fin 1 ⊕ Fin 3))
instance factorPiFintype : Fintype (∀ j : FactorIndex e tr p q r s, FactorVertex j) := by
  classical
  exact Pi.instFintype

def factorReadout (time : ι → ℝ) : (j : FactorIndex e tr p q r s) → ι → FactorVertex j → FactorVertex j → ℝ
  | .inl _,k => completeReadout 2 (Real.cos (2*time k))
  | .inr (.inl _),k => completeReadout 3 (Real.cos (3*time k))
  | .inr (.inr (.inl _)),k => bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time k))
  | .inr (.inr (.inr (.inl _))),k => completeReadout 4 (Real.cos (4*time k))
  | .inr (.inr (.inr (.inr (.inl _)))),k => bipartiteReadout 2 2 (Real.cos (2*time k))
  | .inr (.inr (.inr (.inr (.inr (_))))),k => bipartiteReadout 1 3 (Real.cos (Real.sqrt 3*time k))
def factorAdj : (j : FactorIndex e tr p q r s) → Matrix (FactorVertex j) (FactorVertex j) ℂ
  | .inl _ => completeAdj 2
  | .inr (.inl _) => completeAdj 3
  | .inr (.inr (.inl _)) => bipartiteAdj 1 2
  | .inr (.inr (.inr (.inl _))) => completeAdj 4
  | .inr (.inr (.inr (.inr (.inl _)))) => bipartiteAdj 2 2
  | .inr (.inr (.inr (.inr (.inr (_))))) => bipartiteAdj 1 3
theorem factor_physical (time : ι → ℝ) (j : FactorIndex e tr p q r s)
    (k : ι) (x y : FactorVertex j) :
    Complex.normSq (physicalEvolution (factorAdj j) (time k) x y) =
      factorReadout time j k x y := by
  match j with
  | .inl _ =>
    simpa [factorAdj,factorReadout] using complete_probability_readout 2 (by decide) (time k) x y
  | .inr (.inl _) =>
    simpa [factorAdj,factorReadout] using complete_probability_readout 3 (by decide) (time k) x y
  | .inr (.inr (.inl _)) =>
    simpa [factorAdj,factorReadout,bipartiteRadius,show Real.sqrt 4=2 by norm_num] using
      bipartite_probability_readout 1 2 (by decide) (by decide) (time k) x y
  | .inr (.inr (.inr (.inl _))) =>
    simpa [factorAdj,factorReadout] using complete_probability_readout 4 (by decide) (time k) x y
  | .inr (.inr (.inr (.inr (.inl _)))) =>
    simpa [factorAdj,factorReadout,bipartiteRadius,show Real.sqrt 4=2 by norm_num] using
      bipartite_probability_readout 2 2 (by decide) (by decide) (time k) x y
  | .inr (.inr (.inr (.inr (.inr (_))))) =>
    simpa [factorAdj,factorReadout,bipartiteRadius,show Real.sqrt 4=2 by norm_num] using
      bipartite_probability_readout 1 3 (by decide) (by decide) (time k) x y

theorem factor_rows (time : ι → ℝ) (j : FactorIndex e tr p q r s) : RowNormalized (factorReadout time j) :=
  match j with
  | .inl _ => completeReadout_row 2 _
  | .inr (.inl _) => completeReadout_row 3 _
  | .inr (.inr (.inl _)) => bipartiteReadout_row 1 2 (by decide) (by decide) _
  | .inr (.inr (.inr (.inl _))) => completeReadout_row 4 _
  | .inr (.inr (.inr (.inr (.inl _)))) => bipartiteReadout_row 2 2 (by decide) (by decide) _
  | .inr (.inr (.inr (.inr (.inr (_))))) => bipartiteReadout_row 1 3 (by decide) (by decide) _


set_option maxHeartbeats 1000000 in
theorem elementary_product_necessary (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (piReadout (factorReadout (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s) time))) :
    p ≤ 1 ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 2 ≤ tr) ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 1 ≤ s) ∧
    ¬ (2 ≤ tr ∧ 1 ≤ s) := by
  classical
  let F := factorReadout (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s) time
  have hn := factor_rows (e:=e) (tr:=tr) (p:=p) (q:=q) (r:=r) (s:=s) time
  have single := piUniform_single L F hn h
  have pair := piUniform_pair L F hn h
  obtain ⟨i,hi⟩ := L.exists_pos
  have hp : p ≤ 1 := by
    by_contra! hle
    have hpair := pair (.inr (.inr (.inl ⟨0,by omega⟩))) (.inr (.inr (.inl ⟨1,by omega⟩))) (by simp)
    exact repeated_bipartite_path_no_uniform L _ hpair
  have ha : (1 ≤ q+r ∨ 2 ≤ e) → Real.cos (4*time i) = -1 := by
    rintro (hq | he)
    · by_cases hq4 : 1 ≤ q
      · have hu := single (.inr (.inr (.inr (.inl ⟨0,by omega⟩))))
        have hm := (completeReadout_moment 4 (by decide) L _).mp hu
        norm_num at hm
        exact forced_complete_four L _ hm i hi
      · have hu := single (.inr (.inr (.inr (.inr (.inl ⟨0,by omega⟩)))))
        exact square_matrix_clock L time hu i hi
    · have hu := pair (.inl ⟨0,by omega⟩) (.inl ⟨1,by omega⟩) (by simp)
      exact repeated_edge_matrix_clock L time hu i hi
  have hb : 2 ≤ tr → Real.cos (3*time i) = -1/2 := by
    intro ht
    have hu := pair (.inr (.inl ⟨0,by omega⟩)) (.inr (.inl ⟨1,by omega⟩)) (by simp)
    exact repeated_triangle_matrix_clock L time hu i hi
  have hc : 1 ≤ s → Real.cos (Real.sqrt 3*time i) = -1/2 := by
    intro hs
    have hu := single (.inr (.inr (.inr (.inr (.inr (⟨0,by omega⟩))))))
    exact claw_matrix_clock L time hu i hi
  exact ⟨hp,active_clock_obstruction (time i) ha hb hc⟩
/-- Necessary conditions directly for the tensor product of the physical
single-factor transition matrices; no scalar moment hypotheses. -/
theorem elementary_physical_tensor_necessary (L : Law ι) (time : ι → ℝ)
    (h : Uniform L (piReadout (fun j : FactorIndex e tr p q r s => fun k x y =>
      Complex.normSq (physicalEvolution (factorAdj j) (time k) x y)))) :
    p ≤ 1 ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 2 ≤ tr) ∧
    ¬ ((1 ≤ q+r ∨ 2 ≤ e) ∧ 1 ≤ s) ∧
    ¬ (2 ≤ tr ∧ 1 ≤ s) := by
  apply elementary_product_necessary L time
  have he : (fun j : FactorIndex e tr p q r s => fun k x y =>
      Complex.normSq (physicalEvolution (factorAdj j) (time k) x y)) =
      factorReadout time := by
    funext j k x y
    exact factor_physical time j k x y
  rwa [he] at h

end
end ProductResonance
#print axioms ProductResonance.factor_physical
#print axioms ProductResonance.elementary_product_necessary

#print axioms ProductResonance.elementary_physical_tensor_necessary
