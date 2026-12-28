import ElementaryPhysical
import TripotentCore

open scoped BigOperators Matrix
open Matrix
namespace ProductResonance
noncomputable section

def bipartiteAdj (a b : ℕ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ :=
  fun i j => match i,j with
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0
  | _, _ => 1

theorem bipartite_square (a b : ℕ) (i j : Fin a ⊕ Fin b) :
    (bipartiteAdj a b * bipartiteAdj a b) i j =
      match i,j with
      | .inl _, .inl _ => (b:ℂ)
      | .inr _, .inr _ => (a:ℂ)
      | _, _ => 0 := by
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,bipartiteAdj]

theorem bipartite_cube (a b : ℕ) :
    bipartiteAdj a b * bipartiteAdj a b * bipartiteAdj a b =
      ((a:ℂ)*(b:ℂ)) • bipartiteAdj a b := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [bipartite_square]
  cases i <;> cases j <;> simp [Fintype.sum_sum_type,bipartiteAdj,nsmul_eq_mul] <;> ring

def bipartiteRadius (a b : ℕ) : ℝ := Real.sqrt ((a:ℝ)*(b:ℝ))

theorem bipartite_radius_sq (a b : ℕ) :
    bipartiteRadius a b ^ 2 = (a:ℝ)*(b:ℝ) := by
  unfold bipartiteRadius
  exact Real.sq_sqrt (by positivity)

theorem bipartite_radius_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < bipartiteRadius a b := by unfold bipartiteRadius; positivity

theorem bipartite_normalized_cube (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let D := (1/(bipartiteRadius a b : ℂ)) • bipartiteAdj a b
    D*D*D=D := by
  dsimp
  have hr : (bipartiteRadius a b : ℂ) ≠ 0 :=
    by exact_mod_cast (bipartite_radius_pos a b ha hb).ne'
  have hs : (bipartiteRadius a b : ℂ)^2 = (a:ℂ)*(b:ℂ) := by
    exact_mod_cast bipartite_radius_sq a b
  simp only [smul_mul_smul_comm,bipartite_cube,smul_smul]
  congr 1
  rw [← hs]
  field_simp

theorem bipartite_evolution (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℝ) :
    physicalEvolution (bipartiteAdj a b) t =
      1 + (((Real.cos (bipartiteRadius a b*t)-1:ℝ):ℂ) /
        (bipartiteRadius a b:ℂ)^2) • (bipartiteAdj a b*bipartiteAdj a b) +
      (((Real.sin (bipartiteRadius a b*t):ℝ):ℂ)*Complex.I /
        (bipartiteRadius a b:ℂ)) • bipartiteAdj a b := by
  let r := bipartiteRadius a b
  let D := (1/(r:ℂ)) • bipartiteAdj a b
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (bipartite_radius_pos a b ha hb).ne'
  have hD : D*D*D=D := bipartite_normalized_cube a b ha hb
  have hs : (Complex.I*(t:ℂ)) • bipartiteAdj a b =
      (((r*t:ℝ):ℂ)*Complex.I) • D := by
    dsimp [D]
    rw [smul_smul]
    congr 1
    push_cast
    field_simp <;> ring
  rw [physicalEvolution,hs,exp_tripotent D hD]
  rw [show -(((r*t:ℝ):ℂ)*Complex.I) = (((-(r*t):ℝ):ℂ)*Complex.I) by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg,Real.sin_neg]
  have hc : (↑(Real.cos (r*t)) + ↑(Real.sin (r*t))*Complex.I +
      (↑(Real.cos (r*t)) + ↑(-Real.sin (r*t))*Complex.I))/2-1 =
      ↑(Real.cos (r*t)-1) := by push_cast; ring
  have hsin : (↑(Real.cos (r*t)) + ↑(Real.sin (r*t))*Complex.I -
      (↑(Real.cos (r*t)) + ↑(-Real.sin (r*t))*Complex.I))/2 =
      ↑(Real.sin (r*t))*Complex.I := by push_cast; ring
  rw [hc,hsin]
  change 1 + (↑(Real.cos (r*t)-1):ℂ) • (D*D) +
      (↑(Real.sin (r*t))*Complex.I) • D = 1 +
      ((↑(Real.cos (r*t)-1):ℂ)/(r:ℂ)^2) • (bipartiteAdj a b*bipartiteAdj a b) +
      ((↑(Real.sin (r*t))*Complex.I)/(r:ℂ)) • bipartiteAdj a b
  simp only [D,smul_mul_smul_comm,smul_smul]
  congr 2 <;> ring

theorem bipartite_evolution_entries (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℝ)
    (i j : Fin a ⊕ Fin b) :
    physicalEvolution (bipartiteAdj a b) t i j =
      match i,j with
      | .inl x,.inl y => (↑((if x=y then 1 else 0)+(Real.cos (bipartiteRadius a b*t)-1)/(a:ℝ)) : ℂ)
      | .inr x,.inr y => (↑((if x=y then 1 else 0)+(Real.cos (bipartiteRadius a b*t)-1)/(b:ℝ)) : ℂ)
      | _,_ => ↑(Real.sin (bipartiteRadius a b*t)/bipartiteRadius a b)*Complex.I := by
  have hs : (bipartiteRadius a b:ℂ)^2=(a:ℂ)*(b:ℂ) := by
    exact_mod_cast bipartite_radius_sq a b
  have ha0 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr0 : (bipartiteRadius a b:ℂ) ≠ 0 := by
    exact_mod_cast (bipartite_radius_pos a b ha hb).ne'
  rw [bipartite_evolution a b ha hb t]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,bipartite_square,hs]
  cases i <;> cases j <;> simp [bipartiteAdj,Matrix.one_apply] <;>
    push_cast <;> (try split) <;> simp_all <;> field_simp [ha0,hb0,hr0] <;> ring

def bipartiteReadout (a b : ℕ) (c : ℝ) (i j : Fin a ⊕ Fin b) : ℝ :=
  match i,j with
  | .inl x,.inl y => ((if x=y then 1 else 0)+(c-1)/(a:ℝ))^2
  | .inr x,.inr y => ((if x=y then 1 else 0)+(c-1)/(b:ℝ))^2
  | _,_ => (1-c^2)/((a:ℝ)*(b:ℝ))

theorem bipartite_probability_readout (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℝ)
    (i j : Fin a ⊕ Fin b) :
    Complex.normSq (physicalEvolution (bipartiteAdj a b) t i j) =
      bipartiteReadout a b (Real.cos (bipartiteRadius a b*t)) i j := by
  rw [bipartite_evolution_entries a b ha hb t]
  cases i <;> cases j <;>
    simp only [bipartiteReadout,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_I,mul_one,← pow_two] <;>
    rw [div_pow,bipartite_radius_sq,show Real.sin (bipartiteRadius a b*t)^2 =
      1-Real.cos (bipartiteRadius a b*t)^2 by
      nlinarith [Real.sin_sq_add_cos_sq (bipartiteRadius a b*t)]]

end
end ProductResonance
#print axioms ProductResonance.bipartite_square
#print axioms ProductResonance.bipartite_cube
#print axioms ProductResonance.bipartite_normalized_cube

#print axioms ProductResonance.bipartite_evolution

#print axioms ProductResonance.bipartite_evolution_entries
#print axioms ProductResonance.bipartite_probability_readout
