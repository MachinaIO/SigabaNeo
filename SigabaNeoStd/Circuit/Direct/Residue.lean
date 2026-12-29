import SigabaNeoStd.Circuit.Direct.Butterflies
import SigabaNeoStd.Circuit.WordComponent

/-! Scalar port certificates. Both the residue test and the outputs are
checked, so even a call with a zero modulus is covered by the theorem. -/
namespace SigabaNeo.Circuit.Direct.Residue
open Block Word
set_option autoImplicit false
set_option maxHeartbeats 600000

def push (w a : Nat) (tail : Bus) := append (1*w) (values w [a]) tail

theorem head (w a : Nat) (tail : Bus) : Holds (push w a tail) 0 w a := by
  intro i hi
  rw [push,Nat.zero_add,Nat.one_mul,append_left hi]
  simpa [List.getD] using values_at [a] 0 hi

theorem push_holds {w off a b : Nat} {x : Bus} (h : Holds x off w a) :
    Holds (push w b x) (w+off) w a := by
  intro i hi
  rw [push,Nat.one_mul,Nat.add_assoc,append_right,h _ hi]

def input3 (w a b q : Nat) := push w a (push w b (push w q (stream [])))
def input4 (w a b t q : Nat) := push w a (input3 w b t q)

theorem triple (w a b q : Nat) : Triple (input3 w a b q) w a b q := by
  unfold input3
  refine ⟨head _ _ _,push_holds (head _ _ _),?_⟩
  rw [two_mul]
  exact push_holds (push_holds (head _ _ _))

theorem quad (w a b t q : Nat) : Quad (input4 w a b t q) w a b t q := by
  unfold input4
  have h := triple w b t q
  refine ⟨head _ _ _,push_holds h.left,?_,?_⟩
  · rw [two_mul];exact push_holds h.right
  · rw [show 3*w = w+2*w by omega]; exact push_holds h.modulus

private theorem valid_at {w n a q j : Nat} {x : Bus} (ha : a < 2^w) (hq : q < 2^w)
    (xa : Holds x (j*w) w a) (xq : Holds x (n*w) w q) (hj : j < n) :
    (batch n 1 (fun i => append w (pins (i*w)) (pins (n*w))) (lt w)).run x j =
      decide (a < q) := by
  rw [batch_one _ _ _ hj]
  apply lt_bit _ ha hq
  · intro i hi
    simp only [Function.comp_apply,append_left hi,pins,Pin.read,xa _ hi]
  · intro i hi
    simp only [Function.comp_apply,append_right,pins,Pin.read,xq _ hi]

theorem valid3 {w a b q : Nat} {x : Bus} (hx : Triple x w a b q)
    (ha : a < 2^w) (hb : b < 2^w) (hq : q < 2^w) :
    (residuesValid w 2).run x 0 = (decide (0<q) && (decide (a<q) && (decide (b<q) && true))) := by
  apply Bool.eq_iff_iff.mpr
  rw [residuesValid,seq_run,all_iff]
  have e0 := valid_at (j := 0) ha hq (by simpa using hx.left) hx.modulus (by decide)
  have e1 := valid_at (j := 1) hb hq (by simpa using hx.right) hx.modulus (by decide)
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [e0,decide_eq_true_eq] at h0
    rw [e1,decide_eq_true_eq] at h1
    exact ⟨by omega,h0,h1,trivial⟩
  rintro ⟨_,h0,h1,_⟩ j hj
  interval_cases j
  · exact e0.trans (decide_eq_true h0)
  · exact e1.trans (decide_eq_true h1)

theorem valid4 {w a b t q : Nat} {x : Bus} (hx : Quad x w a b t q)
    (ha : a < 2^w) (hb : b < 2^w) (ht : t < 2^w) (hq : q < 2^w) :
    (residuesValid w 3).run x 0 =
      (decide (0<q) && (decide (a<q) && (decide (b<q) && (decide (t<q) && true)))) := by
  apply Bool.eq_iff_iff.mpr
  rw [residuesValid,seq_run,all_iff]
  have e0 := valid_at (j := 0) ha hq (by simpa using hx.left) hx.modulus (by decide)
  have e1 := valid_at (j := 1) hb hq (by simpa using hx.right) hx.modulus (by decide)
  have e2 := valid_at (j := 2) ht hq hx.twist hx.modulus (by decide)
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    rw [e0,decide_eq_true_eq] at h0
    rw [e1,decide_eq_true_eq] at h1
    rw [e2,decide_eq_true_eq] at h2
    exact ⟨by omega,h0,h1,h2,trivial⟩
  rintro ⟨_,h0,h1,h2,_⟩ j hj
  interval_cases j
  · exact e0.trans (decide_eq_true h0)
  · exact e1.trans (decide_eq_true h1)
  · exact e2.trans (decide_eq_true h2)

private theorem singleton {w : Nat} {xs : List Nat}
    (h : xs.length = 1 ∧ ∀ a ∈ xs, a < 2^w) : ∃ a, xs = [a] ∧ a < 2^w := by
  obtain ⟨a,he⟩ := List.length_eq_one_iff.mp h.1
  subst xs
  exact ⟨a,rfl,h.2 a List.mem_cons_self⟩

theorem inputs3 {d : Component} {w : Nat} {xs : List (List Nat)}
    (hp : d.params = ["w"]) (hi : d.inputs = [port "a",port "b",port "q"])
    (h : d.Shaped [w] d.inputs xs) :
    ∃ a b q, xs = [[a],[b],[q]] ∧ a < 2^w ∧ b < 2^w ∧ q < 2^w := by
  obtain ⟨hl,h⟩ := h
  rw [hi] at h hl
  match xs,hl with
  | [a,b,q],_ =>
    simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_cons,List.not_mem_nil,
      or_false,forall_eq_or_imp,forall_eq,port,Component.env,Size.eval,hp] at h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
    obtain ⟨a',rfl,ha⟩ := singleton (w := w) (xs := a) ⟨i,hi⟩
    obtain ⟨b',rfl,hb⟩ := singleton (w := w) (xs := b) ⟨j,hj⟩
    obtain ⟨q',rfl,hq⟩ := singleton (w := w) (xs := q) ⟨k,hk⟩
    exact ⟨a',b',q',rfl,ha,hb,hq⟩

theorem inputs4 {d : Component} {w : Nat} {xs : List (List Nat)} {u v t : String}
    (hp : d.params = ["w"]) (hi : d.inputs = [port u,port v,port t,port "q"])
    (h : d.Shaped [w] d.inputs xs) :
    ∃ a b c q, xs = [[a],[b],[c],[q]] ∧ a < 2^w ∧ b < 2^w ∧ c < 2^w ∧ q < 2^w := by
  obtain ⟨hl,h⟩ := h
  rw [hi] at h hl
  match xs,hl with
  | [a,b,c,q],_ =>
    simp only [List.zip_cons_cons,List.zip_nil_right,List.mem_cons,List.not_mem_nil,
      or_false,forall_eq_or_imp,forall_eq,port,Component.env,Size.eval,hp] at h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨l,hl⟩⟩ := h
    obtain ⟨a',rfl,ha⟩ := singleton (w := w) (xs := a) ⟨i,hi⟩
    obtain ⟨b',rfl,hb⟩ := singleton (w := w) (xs := b) ⟨j,hj⟩
    obtain ⟨c',rfl,hc⟩ := singleton (w := w) (xs := c) ⟨k,hk⟩
    obtain ⟨q',rfl,hq⟩ := singleton (w := w) (xs := q) ⟨l,hl⟩
    exact ⟨a',b',c',q',rfl,ha,hb,hc,hq⟩

end SigabaNeo.Circuit.Direct.Residue
