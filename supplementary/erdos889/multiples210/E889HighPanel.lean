import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! Packed arithmetic for a panel of projected character columns. Its dictionary
associates each normalized column with the largest prime among the high columns
having that value. Strict ordering makes a shared dictionary index conclusive. -/
namespace Erdos889.HighPanel

structure Tape where
  width : ℕ
  blocks : Array ℕ

def digit (w n i : ℕ) := (n >>> (w*i)) % (2^w)

def Tape.get (t : Tape) (i : ℕ) := digit t.width (t.blocks[i/32]?.getD 0) (i%32)

structure Row where
  q : ℕ
  root : ℕ
  logs : ℕ
  weights : ℕ
  deriving Inhabited

structure Panel where
  order : ℕ
  logWidth : ℕ
  laneWidth : ℕ
  dimensions : ℕ
  low : ℕ
  rows : Array Row
  bases : Tape
  ordinarySlots : Tape
  extraSlots : Tape
  keys : Tape
  owners : Tape
  size : ℕ

def logAt (p : Panel) (w : Row) (b : ℕ) := digit p.logWidth w.logs (b%w.q)

def projected (p : Panel) (b : ℕ) : ℕ :=
  p.rows.foldl (fun n w => n+w.weights*logAt p w b) 0

def code (p : Panel) (x : ℕ) : ℕ :=
  let digits := (List.range p.dimensions).map (fun i => digit p.laneWidth x i % p.order)
  let first := (digits.find? (· != 0)).getD 0
  let inv := ((List.range p.order).find? (fun a => a*first%p.order==1)).getD 0
  digits.foldr (fun a n => a*inv%p.order+p.order*n) 0

def ordinaryCode (p : Panel) (i : ℕ) := code p (projected p (p.bases.get i))

/-- One extra entry for the erasure vector itself and one for each affine line. -/
def extraCode (p : Panel) (i : ℕ) :=
  let w := p.rows[i/(p.order+1)]?.getD default
  let a := i%(p.order+1)
  code p (if a=p.order then w.weights else projected p w.q+a*w.weights)

def extraBase (p : Panel) (i : ℕ) := (p.rows[i/(p.order+1)]?.getD default).q

def adjacent (p : Panel) (i : ℕ) := decide (p.keys.get i < p.keys.get (i+1))

def ordinaryOK (p : Panel) (i : ℕ) :=
  let b := p.bases.get i
  let j := p.ordinarySlots.get i
  let k := p.keys.get j
  decide (j<p.size ∧ ordinaryCode p i=k ∧ p.owners.get j≤b ∧
    (p.low<b → p.owners.get j=b ∧ k≠0))

def extraOK (p : Panel) (i : ℕ) :=
  let j := p.extraSlots.get i
  decide (j<p.size ∧ extraCode p i=p.keys.get j ∧ p.owners.get j≤extraBase p i)

def Span (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ (i : ℕ), a ≤ i → i < b → f i = true

theorem span_finite {f : ℕ → Bool} {a width : ℕ}
    (ok : ∀ i : Fin width, f (a+i.val)=true) : Span f a (a+width) := by
  intro i lo hi
  have e : a+(i-a)=i := by omega
  exact e ▸ ok ⟨i-a,by omega⟩

theorem span_join {f : ℕ → Bool} {a b c : ℕ} (left : Span f a b) (right : Span f b c) :
    Span f a c := by
  intro i lo hi
  by_cases h : i<b
  · exact left i lo h
  · exact right i (by omega) hi

theorem dictionary_injective (p : Panel) (ok : ∀ i, i+1<p.size → adjacent p i=true) :
    Function.Injective (fun i : Fin p.size => p.keys.get i.val) := by
  cases h : p.size with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact of_decide_eq_true (ok i (by rw [h]; exact Nat.succ_lt_succ i.isLt))

/-- A normalized high key cannot be the key of an ordinary smaller prime. -/
theorem ordinary_separates (p : Panel) (inj : Function.Injective (fun i : Fin p.size => p.keys.get i.val))
    {i j : ℕ} (hi : ordinaryOK p i=true) (hj : ordinaryOK p j=true)
    (high : p.low<p.bases.get i) (less : p.bases.get j < p.bases.get i) :
    ordinaryCode p i ≠ ordinaryCode p j := by
  unfold ordinaryOK at hi hj
  dsimp only at hi hj
  obtain ⟨li,ki,_,oi⟩ := of_decide_eq_true hi
  obtain ⟨lj,kj,oj,_⟩ := of_decide_eq_true hj
  intro eq
  have h := @inj ⟨_,li⟩ ⟨_,lj⟩ (ki.symm.trans (eq.trans kj))
  have h' := congrArg (fun x : Fin p.size => p.owners.get x.val) h
  exact (Nat.not_lt_of_ge (((oi high).1.symm.trans h').le.trans oj)) less

theorem extra_separates (p : Panel) (inj : Function.Injective (fun i : Fin p.size => p.keys.get i.val))
    {i j : ℕ} (hi : ordinaryOK p i=true) (hj : extraOK p j=true)
    (high : p.low<p.bases.get i) (less : extraBase p j < p.bases.get i) :
    ordinaryCode p i ≠ extraCode p j := by
  unfold ordinaryOK at hi
  unfold extraOK at hj
  dsimp only at hi hj
  obtain ⟨li,ki,_,oi⟩ := of_decide_eq_true hi
  obtain ⟨lj,kj,oj⟩ := of_decide_eq_true hj
  intro eq
  have h := @inj ⟨_,li⟩ ⟨_,lj⟩ (ki.symm.trans (eq.trans kj))
  have h' := congrArg (fun x : Fin p.size => p.owners.get x.val) h
  exact (Nat.not_lt_of_ge (((oi high).1.symm.trans h').le.trans oj)) less

theorem ordinary_nonzero (p : Panel) {i : ℕ} (hi : ordinaryOK p i=true)
    (high : p.low<p.bases.get i) : ordinaryCode p i≠0 := by
  unfold ordinaryOK at hi
  dsimp only at hi
  obtain ⟨_,ki,_,oi⟩ := of_decide_eq_true hi
  exact ki ▸ (oi high).2

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.ordinary_separates
#print axioms Erdos889.HighPanel.extra_separates
