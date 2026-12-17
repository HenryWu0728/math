module

public import CKW.Quadratic

@[expose] public section

noncomputable section
namespace CKW.Chart
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]
variable {D : Place R k} (p : Chart D)
variable [CharP k 3] [PerfectRing k 3]
variable {s t b i : ℕ}
open scoped Classical
namespace Probe
variable {p} (f : Probe p)

theorem zero_shape (hz : D.Lo f.val (D.e*(f.s+1)+1)) (ht : D.Ex p.T t) (he : 2*t < D.e) :
    f.a=p.A ∧ 0 < f.s ∧ D.Lo (p.eval p.A p.B (1+3^f.s*f.u)) (D.e*(f.s+1)+1) := by
  have ha : f.a=p.A := by
    by_contra h;exact (f.diff_pair ht (by omega) h).2.2.reject hz (by rw [Nat.mul_add,Nat.mul_one];omega)
  have hs : 0 < f.s := by
    by_contra! h;exact (f.quad_ex ht he (by omega) ha).2.reject hz (by rw [Nat.mul_add,Nat.mul_one];omega)
  have h := f.like
  rw [ha,f.agree ha] at h
  exact ⟨ha,hs,by simpa [N] using hz.sub h⟩

theorem zero_big {H : ℕ} (hz : D.Lo f.val (D.e*(f.s+1)+1)) (ht : D.Ex p.T t) (he : D.e=t*H)
    (hh : 2 < H) (hs : CKWBreak.AllowedOrder H) : False := by
  have he' : 2*t < D.e := by rw [he,mul_comm 2];exact Nat.mul_lt_mul_of_pos_left hh (ht.le p.small)
  obtain ⟨_,hp,heval⟩ := f.zero_shape hz ht he'
  obtain ⟨i,_,hi,h1,h2⟩ := p.tie ht he hh hp f.hu heval
  exact CKWBreak.noLargeBreak hi hs h1 h2

theorem one {g : Probe p} {l : ℕ} (m : g.Multiple t l) (hz : D.Lo f.val (D.e*(f.s+1)+1)) : False := by
  obtain ⟨_,hp,heval⟩ := f.zero_shape hz m.ht m.small
  have he : D.e=t*(3^(l+1)*g.order) := by rw [m.he,mul_comm (3^(l+1)),mul_assoc]
  have hh : 2 < 3^(l+1)*g.order := by
    have hq : 3 ≤ 3^(l+1) := Nat.pow_le_pow_right (n:=3) (by decide) (Nat.succ_pos _)
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ g.ord_pos)
  obtain ⟨i,hi,hi',h1,h2⟩ := p.tie m.ht he hh hp f.hu heval
  obtain ⟨rfl',ho⟩ := CKWBreak.uniqueBreak hi' (Nat.succ_pos l) g.shape h1 h2
  subst i
  obtain ⟨Z,hZ⟩ := m.ratio
  rw [ho] at hZ he
  exact m.pair_impossible ho hZ m.small (p.pair_eq m.ht (by rwa [mul_assoc]) hi hi' f.hu hZ heval m.small)
