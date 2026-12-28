import FourierLaw
import Mathlib.NumberTheory.Real.Irrational

open scoped BigOperators
namespace ProductResonance
noncomputable section
variable {Γ : Type*} [AddCommGroup Γ]

abbrev LatticePoly (Γ : Type*) := List (ℝ × Γ)

def latticePair (p q : ℝ × Γ) : LatticePoly Γ :=
  [(p.1*q.1/2,p.2+q.2),(p.1*q.1/2,p.2-q.2)]

def latticeProduct (P Q : LatticePoly Γ) : LatticePoly Γ :=
  P.flatMap (fun p => Q.flatMap (latticePair p))

def latticeReal (f : Γ →+ ℝ) (P : LatticePoly Γ) : FourierPoly :=
  P.map (fun p => (p.1,f p.2))

theorem latticeReal_product (f : Γ →+ ℝ) (P Q : LatticePoly Γ) :
    latticeReal f (latticeProduct P Q) =
      fourierProduct (latticeReal f P) (latticeReal f Q) := by
  simp [latticeReal,latticeProduct,fourierProduct,List.map_flatMap,List.flatMap_map,
    latticePair,fourierPair,Function.comp_def]

def latticeMoment (P : LatticePoly Γ) (m : Γ → ℝ) : ℝ :=
  (P.map (fun p => p.1 * m p.2)).sum

theorem latticeReal_moment (f : Γ →+ ℝ) (P : LatticePoly Γ) (m : ℝ → ℝ) :
    fourierMoment (latticeReal f P) m = latticeMoment P (m ∘ f) := by
  simp [fourierMoment,latticeMoment,latticeReal,List.map_map,Function.comp_def]

def freq12 : (ℤ × ℤ) →+ ℝ where
  toFun a := (a.1:ℝ)+(a.2:ℝ)*Real.sqrt 2
  map_zero' := by simp
  map_add' a b := by simp; ring

theorem freq12_zero_iff (x : ℤ × ℤ) : freq12 x = 0 ↔ x = 0 := by
  rcases x with ⟨a,b⟩
  change ((a:ℝ)+(b:ℝ)*Real.sqrt 2=0) ↔ (a,b)=0
  constructor
  · intro h
    by_cases hb : b=0
    · subst b
      simp at h
      simp [h]
    · exfalso
      apply irrational_sqrt_two.ne_rational (-a) b
      apply (eq_div_iff (by exact_mod_cast hb)).mpr
      push_cast
      linarith
  · intro h
    have ha : a=0 := congrArg Prod.fst h
    have hb : b=0 := congrArg Prod.snd h
    simp [ha,hb]

theorem lattice_ct_freq12 (P : LatticePoly (ℤ × ℤ)) :
    fourierMoment (latticeReal freq12 P) (fun w => if w=0 then 1 else 0) =
      latticeMoment P (fun v => if v=0 then 1 else 0) := by
  rw [latticeReal_moment]
  simp only [Function.comp_def,freq12_zero_iff]

end
end ProductResonance
#print axioms ProductResonance.latticeReal_product
#print axioms ProductResonance.freq12_zero_iff
#print axioms ProductResonance.lattice_ct_freq12
