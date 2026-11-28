import E889OrbitCharacter

/-! An orbit certificate supplies the usual rowOK proof for a packed character table. -/
namespace Erdos889.HighPanel

def orbitEdge (P : Panel) (w : Row) (g a : ℕ) : Bool :=
  decide (logAt P w a < P.order ∧ (a≠0 →
    logAt P w (a*g)=(logAt P w a+1)%P.order))

def orbitStart (P : Panel) (w : Row) (g : ℕ) : Prop :=
  0<g ∧ g<w.q ∧ w.q.Prime ∧ logAt P w 1=0 ∧
  Nat.ModEq w.q (g^((w.q-1)/P.order)) w.root ∧ Nat.ModEq w.q (w.root^P.order) 1 ∧
  ∀ b ∈ (w.q-1).primeFactors, ¬Nat.ModEq w.q (g^((w.q-1)/b)) 1

instance (P : Panel) (w : Row) (g : ℕ) : Decidable (orbitStart P w g) := by
  unfold orbitStart
  infer_instance

theorem orbit_row (P : Panel) (j g : ℕ) (root : rootOK P j=true)
    (start : orbitStart P (P.rows[j]?.getD default) g)
    (edges : ∀ a : Fin (P.rows[j]?.getD default).q, orbitEdge P (P.rows[j]?.getD default) g a=true) :
    rowOK P j=true := by
  let w := P.rows[j]?.getD default
  change orbitStart P w g at start
  obtain ⟨gp,gq,prime,one,rt,period,primitive⟩ := start
  let _ : Fact w.q.Prime := ⟨prime⟩
  let _ : Fact (1<w.q) := ⟨prime.one_lt⟩
  have nz : (g : ZMod w.q)≠0 := by
    intro zero
    exact (Nat.not_dvd_of_pos_of_lt gp gq) ((ZMod.natCast_eq_zero_iff ..).mp zero)
  have full : orderOf (g : ZMod w.q)=w.q-1 := by
    have two := prime.two_le
    apply orderOf_eq_of_pow_and_pow_div_prime (n:=w.q-1) (by omega) (ZMod.pow_card_sub_one_eq_one nz)
    intro b pb dv he
    apply primitive b (Nat.mem_primeFactors.mpr ⟨pb,dv,by omega⟩)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow,Nat.cast_one] using he
  let c (a : ZMod w.q) := logAt P w a.val
  have advance (x : ZMod w.q) (nx : x≠0) : c (x*g)=(c x+1)%P.order := by
    have edge := (of_decide_eq_true (edges ⟨x.val,x.val_lt⟩)).2 ((ZMod.val_ne_zero x).mpr nx)
    simpa only [c,ZMod.val_mul,ZMod.val_natCast,Nat.mod_eq_of_lt gq,logAt,Nat.mod_mod] using edge
  apply Bool.and_eq_true_iff.mpr ⟨root,?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  have lt : a<w.q := List.mem_range.mp ha
  apply decide_eq_true
  refine ⟨(of_decide_eq_true (edges ⟨a,lt⟩)).1,?_⟩
  intro an
  have nonzero : (a : ZMod w.q)≠0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero an) lt) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have result := OrbitCharacter.observed nz full
    (z:=(w.root : ZMod w.q)) (by simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr rt)
    (by simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr period)
    c (by simpa only [c,ZMod.val_one] using one) advance (a : ZMod w.q) nonzero
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa only [Nat.cast_pow,c,ZMod.val_natCast,Nat.mod_eq_of_lt lt] using result

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.orbit_row
