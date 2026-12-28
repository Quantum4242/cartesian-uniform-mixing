import RobustRational

namespace ProductResonance
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- Small executable rational polynomial certificates. Coefficient identities
are decided over rational lists; their real evaluation is proved once. -/
abbrev RatPoly := List ℚ

def rpEval : RatPoly → ℝ → ℝ
  | [],_ => 0
  | a::p,x => (a:ℝ)+x*rpEval p x

def rpAdd : RatPoly → RatPoly → RatPoly
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::rpAdd p q

def rpScale (a : ℚ) (p : RatPoly) : RatPoly := p.map (a*·)

def rpMul : RatPoly → RatPoly → RatPoly
  | [],_ => []
  | a::p,q => rpAdd (rpScale a q) (0::rpMul p q)

def rpPow (p : RatPoly) : ℕ → RatPoly
  | 0 => [1]
  | n+1 => rpMul p (rpPow p n)

theorem rpEval_add (p q : RatPoly) (x : ℝ) :
    rpEval (rpAdd p q) x=rpEval p x+rpEval q x := by
  induction p generalizing q with
  | nil => simp [rpAdd,rpEval]
  | cons a p ih =>
    cases q with
    | nil => simp [rpAdd,rpEval]
    | cons b q => simp [rpAdd,rpEval,ih]; ring

theorem rpEval_scale (a : ℚ) (p : RatPoly) (x : ℝ) :
    rpEval (rpScale a p) x=(a:ℝ)*rpEval p x := by
  induction p with
  | nil => simp [rpScale,rpEval]
  | cons b p ih =>
    simp only [rpScale,List.map_cons,rpEval,Rat.cast_mul] at ih ⊢
    rw [ih]; ring

theorem rpEval_mul (p q : RatPoly) (x : ℝ) :
    rpEval (rpMul p q) x=rpEval p x*rpEval q x := by
  induction p with
  | nil => simp [rpMul,rpEval]
  | cons a p ih =>
    rw [rpMul,rpEval_add,rpEval_scale,rpEval,ih]
    simp [rpEval]
    ring

theorem rpEval_pow (p : RatPoly) (n : ℕ) (x : ℝ) :
    rpEval (rpPow p n) x=(rpEval p x)^n := by
  induction n with
  | zero => simp [rpPow,rpEval]
  | succ n ih => rw [rpPow,rpEval_mul,ih,pow_succ,mul_comm]

/-- Consecutive Chebyshev polynomials, computed without exponential duplication. -/
def chebPair : ℕ → RatPoly × RatPoly
  | 0 => ([1],[0,1])
  | n+1 => let z := chebPair n
           (z.2,rpAdd (rpMul [0,2] z.2) (rpScale (-1) z.1))

theorem chebPair_eval (n : ℕ) (t : ℝ) :
    rpEval (chebPair n).1 (Real.cos t)=Real.cos ((n:ℝ)*t) ∧
    rpEval (chebPair n).2 (Real.cos t)=Real.cos ((n:ℝ)*t+t) := by
  induction n with
  | zero => simp [chebPair,rpEval]
  | succ n ih =>
    have hA : ((n+1:ℕ):ℝ)*t=(n:ℝ)*t+t := by push_cast; ring
    simp only [chebPair,Prod.fst,Prod.snd,Nat.cast_succ] at *
    constructor
    · simpa only [hA,Nat.cast_succ] using ih.2
    · rw [rpEval_add,rpEval_mul,rpEval_scale,ih.1,ih.2]
      simp only [rpEval,Rat.cast_zero,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,mul_zero,
        add_zero,zero_add]
      have he : ((n:ℝ)+1)*t+t=((n:ℝ)*t+t)+t := by ring
      rw [he]
      have hcos := Real.cos_add_cos ((n:ℝ)*t+t+t) ((n:ℝ)*t)
      rw [show (((n:ℝ)*t+t+t)+(n:ℝ)*t)/2=(n:ℝ)*t+t by ring,
        show (((n:ℝ)*t+t+t)-(n:ℝ)*t)/2=t by ring] at hcos
      nlinarith

def chebSeries : ℕ → List ℚ → RatPoly
  | _,[] => []
  | n,a::p => rpAdd (rpScale a (chebPair n).1) (chebSeries (n+1) p)

def seriesFourier : ℕ → ℕ → List ℚ → FourierPoly
  | _,_,[] => []
  | stride,n,a::p => ((a:ℝ),(stride:ℝ)*(n:ℝ))::seriesFourier stride (n+1) p

theorem chebSeries_eval (stride n : ℕ) (p : List ℚ) (t : ℝ) :
    fourierEval (seriesFourier stride n p) t=rpEval (chebSeries n p) (Real.cos ((stride:ℝ)*t)) := by
  induction p generalizing n with
  | nil => simp [seriesFourier,chebSeries,rpEval,fourierEval]
  | cons a p ih =>
    rw [seriesFourier,chebSeries,rpEval_add,rpEval_scale,(chebPair_eval n _).1,←ih]
    simp only [fourierEval,List.map_cons,List.sum_cons]
    rw [show (stride:ℝ)*(n:ℝ)*t=(n:ℝ)*((stride:ℝ)*t) by ring]

/-- Positive combination of (1+x)^j(1-x)^(N-j). The weights include
normalization factors; no general moment-extension theorem is imported. -/
def bernsteinPoly (N : ℕ) : List (ℕ × ℚ) → RatPoly
  | [] => []
  | (j,w)::xs => rpAdd (rpScale w (rpMul (rpPow [1,1] j) (rpPow [1,-1] (N-j))))
                    (bernsteinPoly N xs)

theorem bernstein_nonnegative (N : ℕ) (W : List (ℕ × ℚ)) (x : ℝ)
    (hx : -1≤x) (hx' : x≤1) (hw : ∀ w∈W,0≤w.2) :
    0≤rpEval (bernsteinPoly N W) x := by
  induction W with
  | nil => simp [bernsteinPoly,rpEval]
  | cons w W ih =>
    rcases w with ⟨j,w⟩
    rw [bernsteinPoly,rpEval_add,rpEval_scale,rpEval_mul,rpEval_pow,rpEval_pow]
    have hW : 0≤(w:ℝ) := by exact_mod_cast hw (j,w) (by simp)
    have htail := ih (fun v hv=>hw v (List.mem_cons_of_mem _ hv))
    apply add_nonneg _ htail
    simp [rpEval]
    exact mul_nonneg hW (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem rational_density_nonnegative (stride N : ℕ) (C : List ℚ) (W : List (ℕ×ℚ))
    (hident : chebSeries 0 C=bernsteinPoly N W)
    (hw : ∀ w∈W,0≤w.2) (t : ℝ) :
    0≤fourierEval (seriesFourier stride 0 C) t := by
  rw [chebSeries_eval,hident]
  exact bernstein_nonnegative _ _ _ (Real.neg_one_le_cos _) (Real.cos_le_one _) hw

end
end ProductResonance
#print axioms ProductResonance.chebSeries_eval
#print axioms ProductResonance.rational_density_nonnegative
