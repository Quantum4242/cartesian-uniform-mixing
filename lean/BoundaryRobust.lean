import BoundaryPairs
import RobustPairClassification

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1200000

/-- The boundary factor must attain uniformity on the support, while the
other factor needs only its marginal moments. This is an exact physical
reduction for finite positive-time laws. -/
theorem boundary_robust_iff (k : ElementaryKind) (hk : Boundary k)
    (l : RobustKind) (a b : ℝ) :
    WeightedUAM k (robustKind l) a b ↔
    ∃ (n : ℕ) (L : Law (Fin n)) (time : Fin n → ℝ),
      (∀ i,0<time i) ∧
      (∀ i,0<L.weight i → Real.cos (a*time i)=clockValue k) ∧
      (∀ j : Mode l,L.avg (fun i=>Real.cos ((j.val:ℝ)*(b*time i)))=robustMoment l j) := by
  constructor
  · rintro ⟨n,L,time,ht,hu⟩
    have h := (weighted_pair_physical_iff L time k (robustKind l) a b).mp hu
    have h1 := productUniform_left L _ _ (phase_rows (robustKind l) _) h
    have h2 := productUniform_right L _ _ (phase_rows k _) h
    exact ⟨n,L,time,ht,boundary_uniform_clock k hk L _ h1,
      robust_marginal_moments l L _ h2⟩
  · rintro ⟨n,L,time,ht,hk',hm⟩
    refine ⟨n,L,time,ht,(weighted_pair_physical_iff L time k (robustKind l) a b).mpr ?_⟩
    have hu := robust_moment_uniform l L (fun i=>b*time i) hm
    intro x y
    have he : L.avg (fun i=>productReadout (fun i=>phaseReadout k (a*time i))
          (fun i=>phaseReadout (robustKind l) (b*time i)) i x y) =
        L.avg (fun i=>(1/(Fintype.card (kindVertex k):ℝ))*
          phaseReadout (robustKind l) (b*time i) x.2 y.2) := by
      apply L.avg_congr_support
      intro i hi
      simp only [productReadout,boundary_clock_uniform k hk _ (hk' i hi)]
    rw [he,L.avg_smul,hu]
    simp only [Fintype.card_prod,Nat.cast_mul]
    ring

def singleFreq (b : ℝ) : ℤ →+ ℝ where
  toFun x := (x:ℝ)*b
  map_zero' := by simp
  map_add' x y := by push_cast; ring

def singleObs (l : RobustKind) (j : Mode l) : LatticePoly ℤ := [(1,(j.val:ℤ))]

theorem density_single_nonnegative (l : RobustKind) (b t : ℝ) :
    0≤fourierEval (latticeReal (singleFreq b) (density1D l)) t := by
  simpa [axisY,latticeReal,singleFreq,freqAB,List.map_map,Function.comp_def] using
    density_axisY_nonnegative l 0 b t

theorem singleDensity_ct (l : RobustKind) :
    latticeMoment (density1D l) (fun v=>if v=0 then 1 else 0)=1 := by
  cases l <;> norm_num [density1D,latticeMoment]

theorem singleDensity_moment (l : RobustKind) (j : Mode l) :
    latticeMoment (latticeProduct (density1D l) (singleObs l j))
      (fun v=>if v=0 then 1 else 0)=robustMoment l j := by
  cases l <;> fin_cases j <;>
    norm_num [density1D,singleObs,latticeProduct,latticePair,latticeMoment,robustMoment]

theorem single_density_bound (l : RobustKind) (p : ℝ×ℤ) (hp : p∈density1D l) :
    |p.2|≤(densityDegree l:ℤ) := by
  cases l <;> simp [density1D] at hp <;> rcases hp with rfl|rfl <;> norm_num [densityDegree]

theorem single_product_bound (l : RobustKind) (j : Mode l) (p : ℝ×ℤ)
    (hp : p∈latticeProduct (density1D l) (singleObs l j)) :
    |p.2|≤(densityDegree l:ℤ)+momentDegree l := by
  obtain ⟨x,hx,hpx⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,hyx⟩ := List.mem_flatMap.mp hpx
  simp [singleObs] at hy
  subst y
  have h1 := single_density_bound l x hx
  have h2 : |(j.val:ℤ)|≤(momentDegree l:ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  simp only [latticePair,List.mem_cons,List.not_mem_nil,or_false] at hyx
  rcases hyx with rfl|rfl
  · exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- A single clock progression with no nonzero short alias suffices. -/
theorem boundary_robust_progression (k : ElementaryKind) (hk : Boundary k)
    (l : RobustKind) (a b δ t0 : ℝ) (hd : 0<δ) (ht0 : 0<t0)
    (hclock : ∀ n : ℕ,Real.cos (a*(δ*(n:ℝ)+t0))=clockValue k)
    (hnr : ∀ v : ℤ, |v|≤(densityDegree l:ℤ)+momentDegree l →
      v≠0 → Real.cos (δ*((v:ℝ)*b))≠1) :
    WeightedUAM k (robustKind l) a b := by
  let P := latticeReal (singleFreq b) (density1D l)
  let Q := fun j : Mode l => latticeReal (singleFreq b) (singleObs l j)
  let M := fun w : ℝ => if Real.cos (δ*w)=1 then Real.cos (w*t0) else 0
  have he (R : LatticePoly ℤ) (hR : ∀ p∈R,|p.2|≤(densityDegree l:ℤ)+momentDegree l) :
      fourierMoment (latticeReal (singleFreq b) R) M =
      latticeMoment R (fun v=>if v=0 then 1 else 0) := by
    rw [latticeReal_moment]
    unfold latticeMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    by_cases h : v.2=0
    · simp [M,h,singleFreq]
    · have hn := hnr v.2 (hR v hv) h
      simp [M,h,singleFreq,hn]
  have hm : fourierMoment P M=1 := by
    dsimp only [P]
    rw [he _ (fun p hp=>(single_density_bound l p hp).trans (by omega : (densityDegree l:ℤ)≤(densityDegree l:ℤ)+momentDegree l))]
    exact singleDensity_ct l
  obtain ⟨S,hS⟩ := finite_fourier_cover P Q
  have hco (j : Mode l) :
      fourierMoment (fourierProduct P (Q j)) M = fourierMoment P M*robustMoment l j := by
    rw [hm,one_mul]
    change fourierMoment (fourierProduct (latticeReal _ _) (latticeReal _ _)) M = _
    rw [← latticeReal_product,he _ (single_product_bound l j)]
    exact singleDensity_moment l j
  obtain ⟨n,L,index,hL⟩ := modular_fourier_law δ t0 hd ht0 P Q (robustMoment l) S hS
    (by change 0<fourierMoment P M; rw [hm]; norm_num)
    (fun t _=>density_single_nonnegative l b t) hco
  apply (boundary_robust_iff k hk l a b).mpr
  refine ⟨n,L,fun i=>δ*(index i:ℝ)+t0,fun i=>by positivity,
    fun i _=>hclock (index i),?_⟩
  intro j
  simpa [Q,singleObs,latticeReal,singleFreq,fourierEval,mul_assoc] using hL j

theorem boundary_robust_no_short_alias (k : ElementaryKind) (hk : Boundary k)
    (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (hnr : ∀ v : ℤ, |v|≤(densityDegree l:ℤ)+momentDegree l →
      v≠0 → ∀ z : ℤ, (v:ℝ)*(b/a)≠(z:ℝ)) :
    WeightedUAM k (robustKind l) a b := by
  let δ := 2*Real.pi/a
  let t0 := δ/(clockDenom k:ℝ)
  have hd : 0<δ := by dsimp [δ]; positivity
  have hdK : (0:ℝ)<clockDenom k := by exact_mod_cast clockDenom_pos k
  have ht0 : 0<t0 := by dsimp [t0]; positivity
  apply boundary_robust_progression k hk l a b δ t0 hd ht0
  · intro n
    have he : a*(δ*(n:ℝ)+t0)=2*((clockDenom k*n+1:ℕ):ℝ)*Real.pi/(clockDenom k:ℝ) := by
      dsimp [δ,t0]
      push_cast
      field_simp [ha.ne',hdK.ne']
    apply (boundary_positive_clock k hk _ (mul_pos ha (by positivity))).mpr
    refine ⟨clockDenom k*n+1,by positivity,?_,he⟩
    cases k <;> simp [Boundary] at hk
    all_goals simp only [clockDenom,reduceCtorEq,ite_false,ite_true]; omega
  · intro v hv hn hc
    obtain ⟨z,hz⟩ := (Real.cos_eq_one_iff _).mp hc
    apply hnr v hv hn z
    dsimp [δ] at hz
    apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero))
    field_simp [ha.ne'] at hz ⊢
    linarith

theorem boundary_robust_irrational (k : ElementaryKind) (hk : Boundary k)
    (l : RobustKind) (a b : ℝ) (ha : 0<a) (hirr : Irrational (b/a)) :
    WeightedUAM k (robustKind l) a b := by
  apply boundary_robust_no_short_alias k hk l a b ha
  intro v _ hv z hz
  apply hirr.ne_rational z v
  apply (eq_div_iff (by exact_mod_cast hv)).mpr
  linarith

theorem boundary_robust_large_denominator (k : ElementaryKind) (hk : Boundary k)
    (l : RobustKind) (a b : ℝ) (ha : 0<a)
    (p q : ℕ) (hq : 0<q) (hcop : Nat.Coprime p q)
    (hr : b/a=(p:ℝ)/(q:ℝ)) (hlarge : densityDegree l+momentDegree l<q) :
    WeightedUAM k (robustKind l) a b := by
  apply boundary_robust_no_short_alias k hk l a b ha
  intro v hv hn z hz
  have he : freqAB a b (-z,v)=0 := by
    change ((-z:ℤ):ℝ)*a+(v:ℝ)*b=0
    field_simp [ha.ne'] at hz
    push_cast
    linarith
  have hd := (reduced_relation_divisibility a b ha.ne' p q hq hcop hr (-z,v) he).2
  have hv' : v.natAbs≤densityDegree l+momentDegree l := by
    rw [← Int.natCast_natAbs] at hv
    exact_mod_cast hv
  exact hn (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd (hv'.trans_lt hlarge)))

end
end ProductResonance
#print axioms ProductResonance.boundary_robust_iff
#print axioms ProductResonance.boundary_robust_progression

#print axioms ProductResonance.boundary_robust_irrational
#print axioms ProductResonance.boundary_robust_large_denominator
