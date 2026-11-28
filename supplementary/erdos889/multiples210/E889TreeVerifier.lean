import E889LogBook
import E889ResidueBranches

/-! Residues with the same first-hit support share a linear combination.
Only its right-hand side depends on the new residue. -/
namespace Erdos889.TreeVerifier
open Finset LogBook ResidueBranches

structure Leaf where
  d : ℕ
  fresh : ℕ
  weights : List (ℕ × ℕ)
  scale : ℕ
  modulus : ℕ
  base : ℕ
  bound : ℕ
  deriving Inhabited

structure Node where
  q : ℕ
  children : Array ℤ
  autoPrime : Array ℕ
  deriving Inhabited

def lhs (book : Book) (l : Leaf) (b : ℕ) :=
  ∑ i ∈ l.weights.toFinset, i.2 * log book i.1 b

def leafOK (book : Book) (D R : ℕ) (l : Leaf) : Bool :=
  let s := support R l.d l.fresh
  let N := l.scale*l.modulus
  let t := lhs book l (R+l.d) % N
  hitOK D R l.d l.fresh &&
  l.weights.all (fun i => decide (i.1<book.size ∧ i.1.Prime ∧ i.1∣D ∧
    N∣i.2*(i.1-1) ∧ ¬i.1∣R+l.d ∧ ∀ b ∈ s, ¬i.1∣b)) &&
  (if l.base=0 then decide ((∀ b ∈ s, Nat.ModEq N (lhs book l b) 0) ∧ t≠0%N)
   else decide (0<l.scale ∧ l.base∈s ∧
     650918*1024 ≤ Nat.log 2 (l.base^1024)*(l.bound+1) ∧
     (∀ b ∈ s, Nat.ModEq N (lhs book l b) (if b=l.base then l.scale else 0)) ∧
     l.scale*(t/l.scale)=t ∧
     (l.bound < (t/l.scale)%l.modulus ∨ ((t/l.scale)%l.modulus=0 ∧ l.bound<l.modulus))))

theorem leaf_sound {book : Book} (trusted : Trusted book) {D R : ℕ} (l : Leaf)
    (ok : leafOK book D R l = true) : EmptyClass D R := by
  unfold leafOK at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hit,rows⟩,last⟩ := ok
  apply at_hit hit
  intro x pos sx res cap
  let s := support R l.d l.fresh
  let N := l.scale*l.modulus
  let t := lhs book l (R+l.d) % N
  have each (i : ℕ × ℕ) (mem : i ∈ l.weights.toFinset) :=
    of_decide_eq_true (List.all_eq_true.mp rows i (List.mem_toFinset.mp mem))
  have obs (i : ℕ × ℕ) (mem : i∈l.weights.toFinset) :
      Nat.ModEq (i.1-1) (∑ b ∈ s, log book i.1 b * x.factorization b) (log book i.1 (R+l.d)) := by
    obtain ⟨lt,prime,dq,_,unit,units⟩ := each i mem
    obtain ⟨hm,ret,short,_⟩ := of_decide_eq_true (trusted i.1 lt prime)
    apply AffineCharacter.row s (log book i.1) pos sx.le (res.of_dvd dq)
      (by omega : 0 < i.1-1) (z:=(entry book i.1).generator) (t:=1)
    · apply AffineCharacter.order_verified (by omega)
      · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
      · intro a ha
        simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using short a ha
    · simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr (observed trusted lt prime unit)
    · intro b hb
      simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
        (observed trusted lt prime (units b hb))
  have H := AffineCharacter.combine l.weights.toFinset s (fun i => log book i.1) x.factorization
    (fun i => log book i.1 (R+l.d)) (fun i => i.1-1) Prod.snd N obs
    (fun i hi => (each i hi).2.2.2.1)
  change Nat.ModEq N (∑ b ∈ s, lhs book l b * x.factorization b) (lhs book l (R+l.d)) at H
  have row := H.trans (Nat.mod_modEq (lhs book l (R+l.d)) N).symm
  by_cases zero : l.base=0
  · rw [if_pos zero] at last
    obtain ⟨z,bad⟩ := of_decide_eq_true last
    exact AffineCharacter.inconsistent s _ _ H z bad
  rw [if_neg zero] at last
  obtain ⟨sc,mem,B,unit,dv,bad⟩ := of_decide_eq_true last
  have pm : l.base ∈ x.primeFactors := sx.symm ▸ mem
  have ep := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors pm)
  have ub : x.factorization l.base ≤ l.bound := by
    have single := Finset.single_le_sum (f:=fun b => Nat.log 2 (b^1024)*x.factorization b)
      (fun _ _ => Nat.zero_le _) pm
    by_contra! gt
    exact (Nat.not_lt_of_ge (B.trans (Nat.mul_le_mul_left _ gt))) (single.trans_lt
      (ExponentBudget.weighted (bits:=650918) pos (by decide : 0<1024) cap))
  have iso := Nat.ModEq.sum (s:=s) (fun b hb => (unit b hb).mul_right (x.factorization b))
  have hh : Nat.ModEq N (∑ b ∈ s, lhs book l b * x.factorization b) (l.scale*x.factorization l.base) := by
    simpa [ite_mul,mem,s] using iso
  change Nat.ModEq N _ t at row
  change l.scale*(t/l.scale)=t at dv
  rw [← dv] at row
  have he := Nat.ModEq.mul_left_cancel' sc.ne' (hh.symm.trans row)
  change x.factorization l.base % l.modulus = (t/l.scale)%l.modulus at he
  rcases bad with gt|⟨z,lt⟩
  · change l.bound < (t/l.scale)%l.modulus at gt
    rw [← he] at gt
    exact (Nat.not_lt_of_ge ((Nat.mod_le _ _).trans ub)) gt
  · rw [Nat.mod_eq_of_lt (ub.trans_lt lt),z] at he
    exact ep.ne' he

def residueHit (q r : ℕ) := (q-r%q)%q

def checkTree (book : Book) (leaves : Array Leaf) (nodes : Array Node) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, D, R, node =>
    let v := nodes[node]?.getD default
    decide (R<D ∧ 0<v.q) && (List.range v.q).all fun i =>
      let T := R+D*i
      let h := residueHit v.q T
      match v.children[h]?.getD 0 with
      | .negSucc j => leafOK book (D*v.q) T (leaves[j]?.getD default)
      | .ofNat 0 => autoOK (D*v.q) T h (v.autoPrime[h]?.getD 0) v.q
      | .ofNat (j+1) => checkTree book leaves nodes fuel (D*v.q) T j

theorem tree_sound {book : Book} (trusted : Trusted book) (leaves : Array Leaf) (nodes : Array Node)
    {fuel D R j : ℕ} (ok : checkTree book leaves nodes fuel D R j = true) : EmptyClass D R := by
  induction fuel generalizing D R j with
  | zero => contradiction
  | succ fuel ih =>
    unfold checkTree at ok
    obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lt,pos⟩ := of_decide_eq_true bounds
    apply refine_class lt pos
    intro i
    have this := List.all_eq_true.mp all i.val (List.mem_range.mpr i.isLt)
    dsimp only at this
    split at this
    · intro n big sol res
      exact leaf_sound trusted _ this big sol res
    · intro n big sol res
      exact automatic this big sol res
    · intro n big sol res
      exact ih this big sol res

end Erdos889.TreeVerifier
#print axioms Erdos889.TreeVerifier.tree_sound
