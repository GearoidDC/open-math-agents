import E889TreeVerifier

/-! Check a single node using separately proved surviving children. The
certificate can be split at any depth, including within a single prime's
first-offset tree. -/
namespace Erdos889.TreeShard
open LogBook ResidueBranches TreeVerifier

def childOK (book : Book) (leaves : Array Leaf) (v : Node) (D R i : ℕ)
    (known : List ℕ) : Bool :=
  let T := R+D*i
  let h := residueHit v.q T
  match v.children[h]?.getD 0 with
  | .negSucc j => leafOK book (D*v.q) T (leaves[j]?.getD default)
  | .ofNat 0 => autoOK (D*v.q) T h (v.autoPrime[h]?.getD 0) v.q
  | .ofNat (_+1) => decide (T ∈ known)

def nodeOK (book : Book) (leaves : Array Leaf) (v : Node) (D R : ℕ)
    (known : List ℕ) : Bool :=
  decide (R<D ∧ 0<v.q) && (List.range v.q).all (fun i => childOK book leaves v D R i known)

theorem child_sound {book : Book} (trusted : Trusted book) (leaves : Array Leaf) (v : Node)
    {D R i : ℕ} {known : List ℕ} (proved : ∀ T ∈ known, EmptyClass (D*v.q) T)
    (ok : childOK book leaves v D R i known = true) : EmptyClass (D*v.q) (R+D*i) := by
  unfold childOK at ok
  dsimp only at ok
  split at ok
  · exact leaf_sound trusted _ ok
  · exact automatic ok
  · exact proved _ (of_decide_eq_true ok)

theorem node_sound {book : Book} (trusted : Trusted book) (leaves : Array Leaf) (v : Node)
    {D R : ℕ} {known : List ℕ} (proved : ∀ T ∈ known, EmptyClass (D*v.q) T)
    (ok : nodeOK book leaves v D R known = true) : EmptyClass D R := by
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lt,pos⟩ := of_decide_eq_true bounds
  apply refine_class lt pos
  intro i
  exact child_sound trusted leaves v proved (List.all_eq_true.mp all i.val (List.mem_range.mpr i.isLt))

end Erdos889.TreeShard
#print axioms Erdos889.TreeShard.node_sound
