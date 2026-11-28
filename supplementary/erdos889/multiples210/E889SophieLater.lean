import E889SophiePanel
import E889SophieOld21
import E889SophieOld26
import E889LaterQuartics

/-! Two unbounded first-offset exclusions by factoring at 105 and 130. -/
namespace Erdos889.SophieLater
set_option maxHeartbeats 2000000
open ResidueBranches SophiePanel
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

private def residue (r : Row) := if r.k=21 then 161742330750 else 181151410440
private def forbidden (r : Row) : List ℕ := if r.k=21 then [37,41,73,89,97,101]
  else [37,41,53,61,73,97,101,109,113]

private theorem away {r : Row} (mem : r∈rows) {n p : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (res : Nat.ModEq 200560490130 n (residue r)) (pp : (n+1).Prime)
    (hit : 31∣n+r.k) (hp : p∈forbidden r) : ¬p∣n+5*r.k := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact LaterQuartics.K21.away res big sol hp
  · intro atp
    by_cases eq : p=109
    · subst p
      have aux : 109∣n+21 := by
        change 109∣n+130 at atp
        rw [show n+130=(n+21)+109 by omega] at atp
        exact (Nat.dvd_add_iff_left (dvd_refl 109)).mpr atp
      exact LaterQuartics.no109 big sol pp hit aux
    · apply LaterQuartics.K26.away res big sol _ atp
      change p∈([37,41,53,61,73,97,101,109,113] : List ℕ) at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
      tauto

private theorem closed {r : Row} (mem : r∈rows) : EmptyClass 200560490130 (residue r) := by
  intro n big sol res
  have tab : ∀ r∈rows, 0<r.k ∧ r.k<31 ∧ 5*r.k≤130 ∧ 4<5*r.k ∧ 31∣residue r+r.k ∧
      ∃ s∈LaterQuartics.rows, s.k=r.k := by decide
  obtain ⟨kp,kl,bound,four,dh,s,sm,ke⟩ := tab _ mem
  have hit : 31∣n+r.k := Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd (by decide : 31∣200560490130)).add_right r.k).trans (Nat.modEq_zero_iff_dvd.mpr dh))
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  obtain ⟨z,zpos,dz,shape⟩ := LaterQuartics.quartic sm big sol (ke ▸ hit)
  rw [ke] at shape
  have succ : (n+1).Prime := by
    rcases PowerPairs.large_successor big sol with pp|⟨q,pq,eq⟩
    · exact pp
    · have dd := (by decide : 31∣29682952539240).trans
        (SquareThirtySeven.square_multiple_of_29682952539240 big pq eq sol)
      exact ((Nat.not_le_of_gt kl) (Nat.le_of_dvd kp ((Nat.dvd_add_iff_right dd).mpr hit))).elim
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zpos.ne'
  have wp : 0<w := by have h := Nat.le_of_dvd zpos dz; clear * - h; omega
  let A := w^2+1
  let B := (w+2)^2+1
  have prod : A*B=(w+1)^4+4 := by dsimp only [A,B]; ring
  have shift : n+5*r.k=r.k*(A*B) := by rw [prod,Nat.mul_add,←shape]; omega
  obtain ⟨p,pp,dp,p2,p5,pu,pv⟩ := outside mem div dz shape (m:=w) (Or.inl rfl) wp
  obtain ⟨q,pq,dq,q2,q5,qu,qv⟩ := outside mem div dz shape (m:=w+2) (Or.inr rfl) (by omega)
  have large {v : ℕ} (pr : v.Prime) (dv : v∣A*B) (v2 : v≠2) (v5 : v≠5)
      (vu : v≠r.u) (vv : v≠r.v) : 5*r.k<v := by
    by_contra! low
    have hh : v∣n+5*r.k := shift ▸ dvd_mul_of_dvd_right dv r.k
    have small : v≤29 → v∣5*r.k := by
      intro le
      have all : ∀ b : Fin 30, b.val.Prime → b.val∣6469693230 := by decide
      exact (Nat.dvd_add_iff_right ((all ⟨v,by omega⟩ pr).trans div)).mpr hh
    have t : ∀ r∈rows, ∀ i : Fin 131, i.val≤5*r.k → i.val.Prime → i.val≠2 → i.val≠5 →
        i.val≠r.u → i.val≠r.v → (i.val≤29 → i.val∣5*r.k) →
        ∀ j : Fin i.val, (j.val^4+4)%i.val=0 → i.val∈forbidden r := by decide +kernel
    rw [prod] at dv
    have val := (((Nat.mod_modEq (w+1) v).pow 4).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr dv)
    exact away mem big sol res succ hit
      (t r mem ⟨v,by omega⟩ low pr v2 v5 vu vv small ⟨_,Nat.mod_lt _ pr.pos⟩ val) hh
  have pa : p∣A*B := dvd_mul_of_dvd_left dp _
  have qb : q∣A*B := dvd_mul_of_dvd_right dq _
  have lp := large pp pa p2 p5 pu pv
  have lq := large pq qb q2 q5 qu qv
  have ne : p≠q := by
    rintro rfl
    change p∣B at dq
    have rel : B=A+4*(w+1) := by dsimp only [A,B]; ring
    rw [rel] at dq
    rcases pp.dvd_mul.mp ((Nat.dvd_add_iff_right dp).mpr dq) with d|d
    · have := Nat.le_of_dvd (by decide : 0<4) d
      omega
    · rw [prod] at pa
      have d4 := (Nat.dvd_add_iff_right (dvd_pow d (by decide : 4≠0))).mpr pa
      have := Nat.le_of_dvd (by decide : 0<4) d4
      omega
  exact two_primes (by omega : 0<5*r.k) pp pq ne lp lq
    (shift ▸ dvd_mul_of_dvd_right pa r.k) (shift ▸ dvd_mul_of_dvd_right qb r.k) sol

theorem closes21 : EmptyClass 200560490130 161742330750 :=
  closed (r:=⟨21,53,61⟩) (by decide)

theorem closes26 : EmptyClass 200560490130 181151410440 :=
  closed (r:=⟨26,13,89⟩) (by decide)

end Erdos889.SophieLater
#print axioms Erdos889.SophieLater.closes21
#print axioms Erdos889.SophieLater.closes26
