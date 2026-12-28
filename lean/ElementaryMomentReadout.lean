import FreeElementaryLaw
import BipartiteMoments

open scoped BigOperators Kronecker
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1000000
variable {ι A B C : Type*} [Fintype ι] [Fintype A] [Fintype B] [Fintype C]

/-- Joint basis moments determine the readout of three independent matrix
coefficient expansions, under a single common-time law. -/
theorem avg_three_span (L : Law ι) (f : A → ι → ℝ) (g : B → ι → ℝ)
    (h : C → ι → ℝ) (u : A → ℝ) (v : B → ℝ) (w : C → ℝ)
    (hf : A → ℝ) (hg : B → ℝ) (hh : C → ℝ)
    (hm : ∀ a b c, L.avg (fun i => f a i*g b i*h c i) = hf a*hg b*hh c) :
    L.avg (fun i => (∑ a, u a*f a i)*(∑ b, v b*g b i)*(∑ c, w c*h c i)) =
      (∑ a,u a*hf a)*(∑ b,v b*hg b)*(∑ c,w c*hh c) := by
  have expand (F : A → ℝ) (G : B → ℝ) (H : C → ℝ) :
      (∑ a,u a*F a)*(∑ b,v b*G b)*(∑ c,w c*H c) =
      ∑ c, ∑ b, ∑ a, (u a*v b*w c)*(F a*G b*H c) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [expand]
  simp_rw [L.avg_sum,L.avg_smul,hm]

def completeCoeff (n : ℕ) (x y : Fin n) (j : Fin 2) : ℝ :=
  if j=0 then completeReadout n 0 x y
  else completeReadout n 1 x y-completeReadout n 0 x y

theorem completeCoeff_lin (n : ℕ) (x y : Fin n) (c : ℝ) :
    (∑ j : Fin 2, completeCoeff n x y j*(if j=0 then 1 else c)) =
      completeReadout n c x y := by
  rw [Fin.sum_univ_two]
  simp [completeCoeff]
  by_cases he : x=y <;> simp [completeReadout,he] <;> ring

theorem completeCoeff_eval (n : ℕ) (x y : Fin n) (ω t : ℝ) :
    (∑ j : Fin 2, completeCoeff n x y j*Real.cos (ω*(j.val:ℝ)*t)) =
      completeReadout n (Real.cos (ω*t)) x y := by
  rw [← completeCoeff_lin]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> simp

def pathCoeff (x y : Fin 1 ⊕ Fin 2) (j : Fin 3) : ℝ :=
  let a := bipartiteReadout 1 2 0 x y
  let b := bipartiteReadout 1 2 1 x y
  let c := bipartiteReadout 1 2 (-1) x y
  if j=0 then (b+c+2*a)/4 else if j=1 then (b-c)/2 else (b+c-2*a)/4

theorem pathCoeff_eval (x y : Fin 1 ⊕ Fin 2) (t : ℝ) :
    (∑ j : Fin 3, pathCoeff x y j*Real.cos ((j.val:ℝ)*t)) =
      bipartiteReadout 1 2 (Real.cos t) x y := by
  rw [Fin.sum_univ_three]
  simp [pathCoeff,Real.cos_two_mul]
  cases x <;> cases y <;> simp [bipartiteReadout] <;> (try split) <;> ring

theorem pathCoeff_target (x y : Fin 1 ⊕ Fin 2) :
    (∑ j : Fin 3, pathCoeff x y j*(if j.val=0 then 1 else if j.val=1 then 0 else -1/3)) = 1/3 := by
  rw [Fin.sum_univ_three]
  norm_num [pathCoeff]
  cases x <;> cases y <;> simp [bipartiteReadout] <;> (try split) <;> norm_num
  all_goals try (rename_i h; exact h (Subsingleton.elim _ _))

theorem elementary_moments_uniform (L : Law ι) (time : ι → ℝ)
    (hm : ∀ j : MomentIndex,
      L.avg (fun i => Real.cos (2*(j.1.val:ℝ)*time i) *
        Real.cos (3*(j.2.1.val:ℝ)*time i) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*time i)) = target12 j) :
    Uniform L (productReadout (fun i => completeReadout 2 (Real.cos (2*time i)))
      (productReadout (fun i => completeReadout 3 (Real.cos (3*time i)))
        (fun i => bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time i))))) := by
  intro x y
  let u := completeCoeff 2 x.1 y.1
  let v := completeCoeff 3 x.2.1 y.2.1
  let w := pathCoeff x.2.2 y.2.2
  let f (a : Fin 2) (i : ι) := Real.cos (2*(a.val:ℝ)*time i)
  let g (b : Fin 2) (i : ι) := Real.cos (3*(b.val:ℝ)*time i)
  let h (c : Fin 3) (i : ι) := Real.cos ((c.val:ℝ)*Real.sqrt 2*time i)
  let mf (a : Fin 2) : ℝ := if a.val=0 then 1 else 0
  let mg (b : Fin 2) : ℝ := if b.val=0 then 1 else -1/2
  let mh (c : Fin 3) : ℝ := if c.val=0 then 1 else if c.val=1 then 0 else -1/3
  have hM (a : Fin 2) (b : Fin 2) (c : Fin 3) :
      L.avg (fun i => f a i*g b i*h c i) = mf a*mg b*mh c := hm (a,b,c)
  have he := avg_three_span L f g h u v w mf mg mh hM
  have hE (i : ι) : (∑ a,u a*f a i) = completeReadout 2 (Real.cos (2*time i)) x.1 y.1 :=
    completeCoeff_eval 2 _ _ 2 _
  have hT (i : ι) : (∑ b,v b*g b i) = completeReadout 3 (Real.cos (3*time i)) x.2.1 y.2.1 :=
    completeCoeff_eval 3 _ _ 3 _
  have hP (i : ι) : (∑ c,w c*h c i) =
      bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time i)) x.2.2 y.2.2 := by
    simpa [w,h,mul_assoc] using pathCoeff_eval x.2.2 y.2.2 (Real.sqrt 2*time i)
  have mE : (∑ a,u a*mf a)=1/2 := by
    rw [Fin.sum_univ_two]
    by_cases hxy : x.1=y.1 <;> norm_num [u,mf,completeCoeff,completeReadout,hxy]
  have mT : (∑ b,v b*mg b)=1/3 := by
    rw [Fin.sum_univ_two]
    by_cases hxy : x.2.1=y.2.1 <;> norm_num [v,mg,completeCoeff,completeReadout,hxy]
  have mP : (∑ c,w c*mh c)=1/3 := pathCoeff_target _ _
  simp_rw [hE,hT,hP,mE,mT,mP] at he
  simp only [productReadout,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Nat.cast_mul,Nat.cast_add]
  simp only [← mul_assoc]
  norm_num at he ⊢
  exact he

theorem free_elementary_uniform :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
    Uniform L (productReadout (fun i => completeReadout 2 (Real.cos (2*time i)))
      (productReadout (fun i => completeReadout 3 (Real.cos (3*time i)))
        (fun i => bipartiteReadout 1 2 (Real.cos (Real.sqrt 2*time i))))) := by
  obtain ⟨n,L,time,ht,hm⟩ := free_elementary_moments
  exact ⟨n,L,time,ht,elementary_moments_uniform L time hm⟩

/-- Exact positive-time physical UAM for the non-forced maximal elementary
product K2 × K3 × P3 (Cartesian graph product). -/
theorem free_elementary_physical :
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ), (∀ i,0<time i) ∧
    Uniform L (fun k x y => Complex.normSq (physicalEvolution
      (completeAdj 2 ⊗ₖ (1 : Matrix (Fin 3 × (Fin 1 ⊕ Fin 2)) _ ℂ) +
        (1 : Matrix (Fin 2) _ ℂ) ⊗ₖ
        (completeAdj 3 ⊗ₖ (1 : Matrix (Fin 1 ⊕ Fin 2) _ ℂ) +
          (1 : Matrix (Fin 3) _ ℂ) ⊗ₖ bipartiteAdj 1 2)) (time k) x y)) := by
  obtain ⟨n,L,time,ht,hu⟩ := free_elementary_uniform
  refine ⟨n,L,time,ht,?_⟩
  intro x y
  simp_rw [physicalProbability_product,
    complete_probability_readout 2 (by decide),complete_probability_readout 3 (by decide),
    bipartite_probability_readout 1 2 (by decide) (by decide)]
  have hh := hu x y
  simpa [productReadout,bipartiteRadius] using hh

end
end ProductResonance
#print axioms ProductResonance.avg_three_span
#print axioms ProductResonance.elementary_moments_uniform
#print axioms ProductResonance.free_elementary_uniform

#print axioms ProductResonance.free_elementary_physical
