import WeightedSemantics

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

inductive RobustKind
  | edge | triangle | path
  deriving DecidableEq

def robustKind : RobustKind → ElementaryKind
  | .edge => .edge
  | .triangle => .triangle
  | .path => .path

def momentDegree : RobustKind → ℕ
  | .edge => 1
  | .triangle => 1
  | .path => 2

abbrev Mode (k : RobustKind) := Fin (momentDegree k+1)

def robustCoeff : (k : RobustKind) → kindVertex (robustKind k) →
    kindVertex (robustKind k) → Mode k → ℝ
  | .edge,x,y => completeCoeff 2 x y
  | .triangle,x,y => completeCoeff 3 x y
  | .path,x,y => pathCoeff x y

def robustMoment : (k : RobustKind) → Mode k → ℝ
  | .edge,j => if j.val=0 then 1 else 0
  | .triangle,j => if j.val=0 then 1 else -1/2
  | .path,j => if j.val=0 then 1 else if j.val=1 then 0 else -1/3

theorem robustCoeff_eval (k : RobustKind) (x y : kindVertex (robustKind k)) (t : ℝ) :
    (∑ j : Mode k, robustCoeff k x y j * Real.cos ((j.val:ℝ)*t)) =
      phaseReadout (robustKind k) t x y := by
  cases k
  · change Fin 2 at x y
    change (∑ j : Fin 2, completeCoeff 2 x y j*Real.cos ((j.val:ℝ)*t)) = completeReadout 2 (Real.cos t) x y
    simpa only [one_mul] using completeCoeff_eval 2 x y 1 t
  · change Fin 3 at x y
    change (∑ j : Fin 2, completeCoeff 3 x y j*Real.cos ((j.val:ℝ)*t)) = completeReadout 3 (Real.cos t) x y
    simpa only [one_mul] using completeCoeff_eval 3 x y 1 t
  · exact pathCoeff_eval x y t

theorem robustCoeff_target (k : RobustKind) (x y : kindVertex (robustKind k)) :
    (∑ j : Mode k, robustCoeff k x y j * robustMoment k j) =
      1/(Fintype.card (kindVertex (robustKind k)):ℝ) := by
  cases k
  · change Fin 2 at x y
    change (∑ j : Fin 2, completeCoeff 2 x y j*(if j.val=0 then 1 else 0)) = 1/2
    rw [Fin.sum_univ_two]
    by_cases hxy : x=y <;> norm_num [completeCoeff,completeReadout] <;> simp [hxy] <;> norm_num
  · change Fin 3 at x y
    change (∑ j : Fin 2, completeCoeff 3 x y j*(if j.val=0 then 1 else -1/2)) = 1/3
    rw [Fin.sum_univ_two]
    by_cases hxy : x=y <;> norm_num [completeCoeff,completeReadout] <;> simp [hxy] <;> norm_num
  · exact pathCoeff_target x y

theorem avg_two_span {A B : Type*} [Fintype A] [Fintype B]
    (L : Law ι) (f : A → ι → ℝ) (g : B → ι → ℝ)
    (u : A → ℝ) (v : B → ℝ) (hf : A → ℝ) (hg : B → ℝ)
    (hm : ∀ a b,L.avg (fun i => f a i*g b i)=hf a*hg b) :
    L.avg (fun i => (∑ a,u a*f a i)*(∑ b,v b*g b i)) =
      (∑ a,u a*hf a)*(∑ b,v b*hg b) := by
  have hh := avg_three_span L f g (fun (_ : Unit) (_ : ι) => 1)
    u v (fun _=>1) hf hg (fun _=>1) (by intro a b c; simpa using hm a b)
  simpa using hh

theorem robust_pair_moment_uniform (k l : RobustKind) (a b : ℝ)
    (L : Law ι) (time : ι → ℝ)
    (hm : ∀ j : Mode k, ∀ h : Mode l,
      L.avg (fun i => Real.cos ((j.val:ℝ)*(a*time i))*
        Real.cos ((h.val:ℝ)*(b*time i))) = robustMoment k j*robustMoment l h) :
    Uniform L (productReadout (fun i => phaseReadout (robustKind k) (a*time i))
      (fun i => phaseReadout (robustKind l) (b*time i))) := by
  intro x y
  have he := avg_two_span L (fun j : Mode k => fun i=>Real.cos ((j.val:ℝ)*(a*time i)))
    (fun j : Mode l => fun i=>Real.cos ((j.val:ℝ)*(b*time i)))
    (robustCoeff k x.1 y.1) (robustCoeff l x.2 y.2) (robustMoment k) (robustMoment l) hm
  simp_rw [robustCoeff_eval,robustCoeff_target] at he
  simp only [productReadout,Fintype.card_prod,Nat.cast_mul]
  rw [he]
  ring

/-- The single-factor version is shared with forced-clock / robust pairs. -/
theorem robust_moment_uniform (k : RobustKind) (L : Law ι) (time : ι → ℝ)
    (hm : ∀ j : Mode k,L.avg (fun i=>Real.cos ((j.val:ℝ)*time i))=robustMoment k j) :
    Uniform L (fun i => phaseReadout (robustKind k) (time i)) := by
  intro x y
  have he : (fun i => phaseReadout (robustKind k) (time i) x y) =
      fun i => ∑ j : Mode k,robustCoeff k x y j * Real.cos ((j.val:ℝ)*time i) := by
    funext i
    exact (robustCoeff_eval k x y _).symm
  rw [he,L.avg_sum]
  simp_rw [L.avg_smul,hm]
  exact robustCoeff_target k x y

end
end ProductResonance
#print axioms ProductResonance.robust_pair_moment_uniform
#print axioms ProductResonance.robust_moment_uniform
