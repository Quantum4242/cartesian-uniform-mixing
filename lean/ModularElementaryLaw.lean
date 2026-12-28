import FreeElementaryLaw
import ClockCore

open scoped BigOperators
namespace ProductResonance
noncomputable section
set_option maxHeartbeats 1500000

/-- Transport the existing lattice Fourier certificate to a prescribed grid. -/
theorem grid_elementary_moments (δ a : ℝ) (hd : 0<δ) (ha : 0<a)
    (m : ℤ × ℤ → ℝ)
    (hmap : ∀ v, (if Real.cos (δ*freq12 v)=1 then Real.cos (freq12 v*a) else 0)=m v)
    (hm : 0 < latticeMoment density12 m)
    (hco : ∀ j : MomentIndex, latticeMoment (latticeProduct density12 (observable12 j)) m =
      latticeMoment density12 m * target12 j) :
    ∃ (n : ℕ) (L : Law (Fin n)) (index : Fin n → ℕ), ∀ j : MomentIndex,
      L.avg (fun i => Real.cos (2*(j.1.val:ℝ)*(δ*(index i:ℝ)+a)) *
        Real.cos (3*(j.2.1.val:ℝ)*(δ*(index i:ℝ)+a)) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*(δ*(index i:ℝ)+a))) = target12 j := by
  let P := latticeReal freq12 density12
  let Q := fun j => latticeReal freq12 (observable12 j)
  let mm := fun w => if Real.cos (δ*w)=1 then Real.cos (w*a) else 0
  have ht (R : LatticePoly (ℤ × ℤ)) :
      fourierMoment (latticeReal freq12 R) mm=latticeMoment R m := by
    rw [latticeReal_moment]
    congr 1
    funext v
    exact hmap v
  obtain ⟨S,hS⟩ := finite_fourier_cover P Q
  obtain ⟨n,L,index,hL⟩ := modular_fourier_law δ a hd ha P Q target12 S hS
    (by change 0<fourierMoment P mm; rw [ht]; exact hm)
    (fun t _ => density12_nonnegative t) (by
      intro j
      change fourierMoment (fourierProduct P (Q j)) mm = fourierMoment P mm*target12 j
      dsimp [P,Q]
      rw [← latticeReal_product,ht,ht,hco])
  refine ⟨n,L,index,?_⟩
  intro j
  simpa only [Q,observable12_eval] using hL j

theorem rational_grid_alias (d : ℤ) (hd : 0<d) (v : ℤ × ℤ) :
    Real.cos ((2*Real.pi/(d:ℝ))*freq12 v)=1 ↔ v.2=0 ∧ d∣v.1 := by
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
    have hx : freq12 v = (d*k:ℤ) := by
      push_cast
      apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero))
      field_simp [hd0] at hk ⊢
      linarith
    have hz : freq12 (v.1-d*k,v.2)=0 := by
      change ((v.1-d*k:ℤ):ℝ)+(v.2:ℝ)*Real.sqrt 2=0
      push_cast
      change (v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2=((d*k:ℤ):ℝ) at hx
      push_cast at hx
      linarith
    have hv := (freq12_zero_iff _).mp hz
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    exact ⟨h2,⟨k,by exact sub_eq_zero.mp h1⟩⟩
  · rintro ⟨h2,k,h1⟩
    apply (Real.cos_eq_one_iff _).mpr
    refine ⟨k,?_⟩
    change (k:ℝ)*(2*Real.pi)=(2*Real.pi/(d:ℝ))*((v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2)
    rw [h2,h1]
    push_cast
    field_simp
    ring

theorem cos_pi_int_parity (k : ℤ) : Real.cos ((k:ℝ)*Real.pi) =
    if 2∣k then 1 else -1 := by
  by_cases h : 2∣k
  · obtain ⟨j,hj⟩ := h
    rw [if_pos (show 2∣k from ⟨j,hj⟩),hj]
    push_cast
    rw [show (2:ℝ)*(j:ℝ)*Real.pi=(j:ℝ)*(2*Real.pi) by ring,Real.cos_int_mul_two_pi]
  · rw [if_neg h]
    have hj : k=2*(k/2)+1 := by omega
    rw [show (k:ℝ)*Real.pi=((k/2:ℤ):ℝ)*(2*Real.pi)+Real.pi by
      have hh : (k:ℝ)=2*((k/2:ℤ):ℝ)+1 := by exact_mod_cast hj
      rw [hh]; ring,Real.cos_int_mul_two_pi_add_pi]

theorem cos_thirds_int (k : ℤ) : Real.cos ((k:ℝ)*(2*Real.pi/3)) =
    if 3∣k then 1 else -1/2 := by
  by_cases h : 3∣k
  · obtain ⟨j,hj⟩ := h
    rw [if_pos (show 3∣k from ⟨j,hj⟩),hj]
    push_cast
    rw [show (3:ℝ)*(j:ℝ)*(2*Real.pi/3)=(j:ℝ)*(2*Real.pi) by ring,Real.cos_int_mul_two_pi]
  · rw [if_neg h]
    have hr : k%3=1 ∨ k%3=2 := by omega
    rcases hr with hr|hr
    · have hh : (k:ℝ)=3*((k/3:ℤ):ℝ)+1 := by exact_mod_cast (show k=3*(k/3)+1 by omega)
      rw [show (k:ℝ)*(2*Real.pi/3)=2*Real.pi/3+((k/3:ℤ):ℝ)*(2*Real.pi) by rw [hh]; ring,
        Real.cos_add_int_mul_two_pi,cos_two_pi_over_three]
    · have hh : (k:ℝ)=3*((k/3:ℤ):ℝ)+2 := by exact_mod_cast (show k=3*(k/3)+2 by omega)
      rw [show (k:ℝ)*(2*Real.pi/3)= -(2*Real.pi/3)+(((k/3:ℤ)+1:ℤ):ℝ)*(2*Real.pi) by rw [hh]; push_cast; ring,
        Real.cos_add_int_mul_two_pi,Real.cos_neg,cos_two_pi_over_three]

def momentA (v : ℤ × ℤ) : ℝ :=
  if v.2=0 ∧ 4∣v.1 then if 8∣v.1 then 1 else -1 else 0

def momentB (v : ℤ × ℤ) : ℝ :=
  if v.2=0 ∧ 3∣v.1 then if 9∣v.1 then 1 else -1/2 else 0

theorem mapA (v : ℤ × ℤ) :
    (if Real.cos ((Real.pi/2)*freq12 v)=1 then Real.cos (freq12 v*(Real.pi/4)) else 0)=momentA v := by
  rw [show Real.pi/2=2*Real.pi/(4:ℝ) by ring]
  simp only [show Real.cos ((2*Real.pi/(4:ℝ))*freq12 v)=1 ↔ v.2=0 ∧ 4∣v.1 by
    exact rational_grid_alias 4 (by decide) v]
  unfold momentA
  split
  · rename_i hv
    obtain ⟨h2,k,h1⟩ := hv
    rw [show freq12 v*(Real.pi/4)=(k:ℝ)*Real.pi by
      change ((v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2)*(Real.pi/4)=_
      rw [h2,h1]; push_cast; ring,cos_pi_int_parity]
    have he : 2∣k ↔ 8∣v.1 := by rw [h1]; omega
    simp only [he]
  · rfl

theorem mapB (v : ℤ × ℤ) :
    (if Real.cos ((2*Real.pi/3)*freq12 v)=1 then Real.cos (freq12 v*(2*Real.pi/9)) else 0)=momentB v := by
  simp only [show Real.cos ((2*Real.pi/(3:ℝ))*freq12 v)=1 ↔ v.2=0 ∧ 3∣v.1 by
    exact rational_grid_alias 3 (by decide) v]
  unfold momentB
  split
  · rename_i hv
    obtain ⟨h2,k,h1⟩ := hv
    rw [show freq12 v*(2*Real.pi/9)=(k:ℝ)*(2*Real.pi/3) by
      change ((v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2)*(2*Real.pi/9)=_
      rw [h2,h1]; push_cast; ring,cos_thirds_int]
    have he : 3∣k ↔ 9∣v.1 := by rw [h1]; omega
    simp only [he]
  · rfl

theorem density12_moments_A : ∀ j : MomentIndex,
    latticeMoment (latticeProduct density12 (observable12 j)) momentA =
      latticeMoment density12 momentA * target12 j := by
  rintro ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [density12,observable12,latticeProduct,latticePair,latticeMoment,
      target12,momentA,Prod.ext_iff]

theorem density12_moments_B : ∀ j : MomentIndex,
    latticeMoment (latticeProduct density12 (observable12 j)) momentB =
      latticeMoment density12 momentB * target12 j := by
  rintro ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [density12,observable12,latticeProduct,latticePair,latticeMoment,
      target12,momentB,Prod.ext_iff]

theorem gridA_moments :
    ∃ (n : ℕ) (L : Law (Fin n)) (index : Fin n → ℕ), ∀ j : MomentIndex,
      L.avg (fun i => Real.cos (2*(j.1.val:ℝ)*(Real.pi/2*(index i:ℝ)+Real.pi/4)) *
        Real.cos (3*(j.2.1.val:ℝ)*(Real.pi/2*(index i:ℝ)+Real.pi/4)) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*(Real.pi/2*(index i:ℝ)+Real.pi/4))) = target12 j :=
  grid_elementary_moments _ _ (by positivity) (by positivity) momentA mapA
    (by norm_num [density12,latticeProduct,latticePair,latticeMoment,momentA,Prod.ext_iff]) 
    (hco:=density12_moments_A)

theorem gridB_moments :
    ∃ (n : ℕ) (L : Law (Fin n)) (index : Fin n → ℕ), ∀ j : MomentIndex,
      L.avg (fun i => Real.cos (2*(j.1.val:ℝ)*(2*Real.pi/3*(index i:ℝ)+2*Real.pi/9)) *
        Real.cos (3*(j.2.1.val:ℝ)*(2*Real.pi/3*(index i:ℝ)+2*Real.pi/9)) *
        Real.cos ((j.2.2.val:ℝ)*Real.sqrt 2*(2*Real.pi/3*(index i:ℝ)+2*Real.pi/9))) = target12 j :=
  grid_elementary_moments _ _ (by positivity) (by positivity) momentB mapB
    (by norm_num [density12,latticeProduct,latticePair,latticeMoment,momentB,Prod.ext_iff])
    (hco:=density12_moments_B)

end
end ProductResonance
#print axioms ProductResonance.rational_grid_alias
#print axioms ProductResonance.gridA_moments
#print axioms ProductResonance.gridB_moments
