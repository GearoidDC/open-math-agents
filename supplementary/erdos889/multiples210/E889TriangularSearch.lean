import E889TriangularArithmetic

/-! A finite verifier for triangular systems of weighted exponent congruences. -/
namespace Erdos889.TriangularSearch
open TriangularStep

structure Step where
  h : ℕ
  m : ℕ
  rhs : ℕ
  coeff : List ℕ
  weight : ℕ
  deriving Inhabited

def dot (coeff prior : List ℕ) := ((coeff.zip prior).map fun (a,e) => a*e).sum

def allowed : List Step → List ℕ → ℕ → List ℕ → Prop
  | [], _, _, [] => True
  | s::ss, prior, budget, e::es =>
    0 < e ∧ 0<s.h ∧ 0<s.m ∧ 0<s.weight ∧ s.weight*e≤budget ∧
    Nat.ModEq (s.h*s.m) (dot s.coeff prior+s.h*e) s.rhs ∧
    allowed ss (prior++[e]) (budget-s.weight*e) es
  | _, _, _, _ => False

/-- The supplied terminal test can exclude all tuples or check a separate witness at each survivor. -/
def verify (terminal : List ℕ → Bool) : List Step → List ℕ → ℕ → Bool
  | [], prior, _ => terminal prior
  | s::ss, prior, budget =>
    let a := dot s.coeff prior
    let gapValue := remainder (s.h*s.m) a s.rhs
    let r := gapValue/s.h
    let bound := budget/s.weight
    gapValue%s.h != 0 || (List.range (bound/s.m+1)).all fun i =>
      let e := r+s.m*i
      decide (e=0 ∨ bound < e) || verify terminal ss (prior++[e]) (budget-s.weight*e)

theorem correct (terminal : List ℕ → Bool) (ss : List Step) (prior : List ℕ) (budget : ℕ)
    (es : List ℕ) (possible : allowed ss prior budget es)
    (ok : verify terminal ss prior budget=true) : terminal (prior++es)=true := by
  induction ss generalizing es prior budget with
  | nil =>
    cases es with
    | nil => simpa [verify] using ok
    | cons => contradiction
  | cons s ss ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨pos,hp,mp,wp,cost,modEq,rest⟩ := possible
      let a := dot s.coeff prior
      let gapValue := remainder (s.h*s.m) a s.rhs
      have scaled : s.h*(e%s.m)=gapValue := by
        have h := residue (Nat.mul_pos hp mp) modEq
        rwa [Nat.mul_mod_mul_left] at h
      have divide : gapValue%s.h=0 := Nat.mod_eq_zero_of_dvd ⟨_,scaled.symm⟩
      have rvalue : gapValue/s.h=e%s.m := by rw [←scaled,Nat.mul_div_cancel_left _ hp]
      have cap : e≤budget/s.weight := (Nat.le_div_iff_mul_le wp).mpr (by simpa [Nat.mul_comm] using cost)
      have member := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (c:=s.m) cap))
      change (gapValue%s.h != 0 || _)=true at ok
      simp only [divide,bne_self_eq_false,Bool.false_or] at ok
      have child := List.all_eq_true.mp ok (e/s.m) member
      have index : gapValue/s.h+s.m*(e/s.m)=e := by rw [rvalue,Nat.mod_add_div]
      change (decide (_=0 ∨ _ < _) || verify terminal ss (prior++[_]) (budget-s.weight*_))=true at child
      rw [index] at child
      simp only [pos.ne',Nat.not_lt_of_ge cap,or_self,decide_false,Bool.false_or] at child
      simpa only [List.append_assoc,List.singleton_append] using ih _ _ _ rest child

end Erdos889.TriangularSearch
#print axioms Erdos889.TriangularSearch.correct
