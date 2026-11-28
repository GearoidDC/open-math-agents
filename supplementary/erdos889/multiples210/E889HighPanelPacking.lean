import E889HighPanel

/-! Kronecker substitution for a whole column. The digits of a sum of packed
weight vectors are the ordinary integer dot products when each lane fits. -/
namespace Erdos889.HighPanel

def packVec (radix : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | d+1, v => v 0 + radix * packVec radix d (fun j => v (j+1))

theorem packVec_add (radix d : ℕ) (x y : ℕ → ℕ) :
    packVec radix d (fun j => x j+y j)=packVec radix d x+packVec radix d y := by
  induction d generalizing x y with
  | zero => rfl
  | succ d ih =>
    simp only [packVec,ih,mul_add]
    omega

theorem packVec_mul (radix d a : ℕ) (x : ℕ → ℕ) :
    packVec radix d (fun j => x j*a)=packVec radix d x*a := by
  induction d generalizing x with
  | zero => simp [packVec]
  | succ d ih => simp only [packVec,ih,add_mul,mul_assoc]

theorem unpackVec (width d : ℕ) (x : ℕ → ℕ) (fits : ∀ j, j<d → x j<2^width)
    {i : ℕ} (lim : i<d) : digit width (packVec (2^width) d x) i = x i := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow]
  induction d generalizing x i with
  | zero => omega
  | succ d ih =>
    have small := fits 0 (Nat.zero_lt_succ d)
    have pos : 0<2^width := by positivity
    cases i with
    | zero => simp [packVec,Nat.mod_eq_of_lt small]
    | succ i =>
      rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(width*i)),← Nat.div_div_eq_div_mul,
        packVec,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]
      exact ih (fun j => x (j+1)) (fun j h => fits _ (Nat.succ_lt_succ h)) (Nat.lt_of_succ_lt_succ lim)

theorem packed_dot {α : Type*} (radix d : ℕ) (rows : List α) (weights : α → ℕ → ℕ)
    (coefficient : α → ℕ) :
    (rows.map (fun w => packVec radix d (weights w)*coefficient w)).sum =
    packVec radix d (fun i => (rows.map fun w => weights w i * coefficient w).sum) := by
  induction rows with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction d with
    | zero => rfl
    | succ d ih => simpa [packVec] using congrArg (radix*·) ih
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [packVec_add,packVec_mul]

def weight (p : Panel) (w : Row) (i : ℕ) := digit p.laneWidth w.weights i

def naturalDot (p : Panel) (b i : ℕ) :=
  (p.rows.toList.map fun w => weight p w i * logAt p w b).sum

def layoutOK (p : Panel) (j : ℕ) : Bool :=
  let w := p.rows[j]?.getD default
  decide (w.weights = packVec (2^p.laneWidth) p.dimensions (weight p w) ∧
    ∀ i : Fin p.dimensions, weight p w i.val < p.order)

def FitsLayout (p : Panel) := ∀ w ∈ p.rows, w.weights = packVec (2^p.laneWidth) p.dimensions (weight p w)

private theorem fold_sum {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun n x => n+f x) a = a+(l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem projected_repr (p : Panel) (layout : FitsLayout p) (b : ℕ) :
    projected p b = packVec (2^p.laneWidth) p.dimensions (naturalDot p b) := by
  unfold projected
  rw [← Array.foldl_toList,fold_sum,Nat.zero_add]
  unfold naturalDot
  rw [← packed_dot (2^p.laneWidth) p.dimensions p.rows.toList (weight p) (fun w => logAt p w b)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w mem
  exact congrArg (· * logAt p w b) (layout w (Array.mem_toList_iff.mp mem))

theorem projected_lane (p : Panel) (layout : FitsLayout p) (b i : ℕ)
    (bound : ∀ j, j<p.dimensions → naturalDot p b j<2^p.laneWidth) (lim : i<p.dimensions) :
    digit p.laneWidth (projected p b) i = naturalDot p b i := by
  rw [projected_repr p layout b]
  exact unpackVec _ _ _ bound lim

theorem affine_lane (p : Panel) (layout : FitsLayout p) (b i a : ℕ) (w : Row) (mem : w∈p.rows)
    (bound : ∀ j, j<p.dimensions → naturalDot p b j+a*weight p w j<2^p.laneWidth) (lim : i<p.dimensions) :
    digit p.laneWidth (projected p b+a*w.weights) i = naturalDot p b i+a*weight p w i := by
  rw [projected_repr p layout b,layout w mem,Nat.mul_comm a,← packVec_mul,← packVec_add]
  simpa only [Nat.mul_comm (weight p w _) a] using
    (unpackVec p.laneWidth p.dimensions (fun j => naturalDot p b j+weight p w j*a)
      (fun j h => by simpa only [Nat.mul_comm (weight p w j) a] using bound j h) lim)

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.packed_dot
#print axioms Erdos889.HighPanel.unpackVec
#print axioms Erdos889.HighPanel.projected_lane
#print axioms Erdos889.HighPanel.affine_lane
