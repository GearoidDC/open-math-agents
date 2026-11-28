import E889PellFive

/-! Quadratic characters force a hypothetical smooth Sophie factor to be a square
or five times a square. Both possibilities contradict its form. -/
namespace Erdos889.SophiePanel
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

structure Row where
  k : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

def rows : List Row := [⟨21,53,61⟩,⟨26,13,89⟩]

private theorem smooth {u v : ℕ} (m : ℕ) (pos : 0 < m)
    (sup : ∀ p : ℕ, p.Prime → p∣m → p=2 ∨ p=5 ∨ p=u ∨ p=v) :
    ∃ a b c d : ℕ, m=2^a*5^b*u^c*v^d := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact ⟨0,0,0,0,by simp⟩
  | prime_mul p s pp ih =>
    obtain ⟨a,b,c,d,h⟩ := ih (Nat.pos_of_mul_pos_left pos)
      (fun q pq dv => sup q pq (dvd_mul_of_dvd_right dv _))
    rcases sup p pp (dvd_mul_right p s) with rfl|rfl|rfl|rfl
    · exact ⟨a+1,b,c,d,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b+1,c,d,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b,c+1,d,by rw [h,pow_succ]; ring⟩
    · exact ⟨a,b,c,d+1,by rw [h,pow_succ]; ring⟩

private def mods : List ℕ := [11,19,29]

private def parity (r : Row) (a b c d : ℕ) : Bool :=
  mods.all fun q =>
    let t := (q-1)/2
    decide (Nat.ModEq q ((2^t)^a*(5^t)^b*(r.u^t)^c*(r.v^t)^d) 1)

theorem outside {r : Row} (mem : r∈rows) {n z m : ℕ} (div : 6469693230∣n) (dz : 31∣z)
    (shape : n+r.k=r.k*z^4) (adj : m+1=z ∨ z+1=m) (pos : 0 < m) :
    ∃ p, Nat.Prime p ∧ p∣m^2+1 ∧ p≠2 ∧ p≠5 ∧ p≠r.u ∧ p≠r.v := by
  by_contra! none
  obtain ⟨a,b,c,d,eq⟩ := smooth (u:=r.u) (v:=r.v) (m^2+1) (by omega) (fun p hp dv => by
    by_cases e2 : p=2
    · exact Or.inl e2
    by_cases e5 : p=5
    · exact Or.inr (Or.inl e5)
    by_cases eu : p=r.u
    · exact Or.inr (Or.inr (Or.inl eu))
    exact Or.inr (Or.inr (Or.inr (none p hp dv e2 e5 eu))))
  have low : a<2 := by
    by_contra! ge
    have dv : 4∣m^2+1 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 ge) _) _) _
    have tab : ∀ i : Fin 4, (i.val^2+1)%4≠0 := by decide
    exact tab ⟨_,Nat.mod_lt _ (by decide)⟩
      ((((Nat.mod_modEq m 4).pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have shift (q : ℕ) : ((m%q+1)%q=z%q) ∨ ((z%q+1)%q=m%q) := by
    rcases adj with h|h
    · left
      simpa only [Nat.ModEq,h] using (Nat.mod_modEq m q).add_right 1
    · right
      simpa only [Nat.ModEq,h] using (Nat.mod_modEq z q).add_right 1
  have red (q : ℕ) (dq : q∣6469693230) : Nat.ModEq q (r.k*(z%q)^4) r.k := by
    have rr := (Nat.modEq_zero_iff_dvd.mpr (dq.trans div)).add_right r.k
    rw [zero_add,shape] at rr
    exact (((Nat.mod_modEq z q).pow 4).mul_left r.k).trans rr
  have a21 : r.k=21 → a=0 := by
    intro h
    by_contra nz
    have dv : 2∣m^2+1 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self 2 nz) _) _) _
    have tab : ∀ i j : Fin 2, (21*i.val^4)%2=21%2 →
        ((j.val+1)%2=i.val ∨ (i.val+1)%2=j.val) → (j.val^2+1)%2≠0 := by decide
    exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
      (h ▸ red 2 (by decide)) (shift 2)
      ((((Nat.mod_modEq m 2).pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have test : parity r (a%2) (b%2) (c%2) (d%2) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    let t := (q-1)/2
    have data : ∀ r∈rows, ∀ q∈mods, let t := (q-1)/2
      0<q ∧ q∣6469693230 ∧ Nat.ModEq q ((2^t)^2) 1 ∧ Nat.ModEq q ((5^t)^2) 1 ∧
      Nat.ModEq q ((r.u^t)^2) 1 ∧ Nat.ModEq q ((r.v^t)^2) 1 ∧ ∀ i j : Fin q,
      (r.k*i.val^4)%q=r.k%q → ((j.val+1)%q=i.val ∨ (i.val+1)%q=j.val) →
      Nat.ModEq q ((j.val^2+1)^t) 1 := by decide +kernel
    obtain ⟨qp,dq,e2,e5,eu,ev,target⟩ := data r mem q hq
    have actual := (((Nat.mod_modEq m q).pow 2).add_right 1).pow t
    have val := actual.symm.trans (target ⟨_,Nat.mod_lt _ qp⟩ ⟨_,Nat.mod_lt _ qp⟩
      (red q dq) (shift q))
    rw [eq,mul_pow,mul_pow,mul_pow,pow_right_comm 2,pow_right_comm 5,pow_right_comm r.u,
      pow_right_comm r.v] at val
    exact ((((NeighborSquare.periodic e2 a).mul (NeighborSquare.periodic e5 b)).mul
      (NeighborSquare.periodic eu c)).mul (NeighborSquare.periodic ev d)).trans val
  have table : ∀ r∈rows, ∀ a b c d : Fin 2, (r.k=21 → a.val=0) →
      parity r a b c d = true → a.val=0 ∧ c.val=0 ∧ d.val=0 := by decide +kernel
  obtain ⟨ra,rc,rd⟩ := table r mem ⟨a%2,Nat.mod_lt _ (by decide)⟩
    ⟨b%2,Nat.mod_lt _ (by decide)⟩ ⟨c%2,Nat.mod_lt _ (by decide)⟩
    ⟨d%2,Nat.mod_lt _ (by decide)⟩ (fun h => by rw [a21 h]) test
  dsimp only at ra rc rd
  have group (x a : ℕ) : x^a=x^(a%2)*(x^(a/2))^2 := by
    rw [←pow_mul,←pow_add,show a%2+a/2*2=a by omega]
  let y := 5^(b/2)*r.u^(c/2)*r.v^(d/2)
  have form : m^2+1=5^(b%2)*y^2 := by
    rw [eq,show a=0 by omega,group 5 b,group r.u c,group r.v d,rc,rd]
    dsimp only [y]
    ring
  by_cases even : b%2=0
  · simp only [even,pow_zero,one_mul] at form
    by_cases le : y ≤ m
    · have := Nat.pow_le_pow_left le 2
      omega
    · have := Nat.pow_le_pow_left (show m+1≤y by omega) 2
      nlinarith only [form,this,pos]
  · rw [show b%2=1 by omega,pow_one] at form
    obtain ⟨one,thirty⟩ := PellFive.excludes_neighbors form
    have tab : ∀ i : Fin 31, ((i.val+1)%31=0 ∨ 1=i.val) → i.val=1 ∨ i.val=30 := by decide
    have mm := shift 31
    rw [Nat.mod_eq_zero_of_dvd dz] at mm
    exact (tab ⟨_,Nat.mod_lt _ (by decide)⟩ mm).elim one thirty

end Erdos889.SophiePanel
#print axioms Erdos889.SophiePanel.outside
