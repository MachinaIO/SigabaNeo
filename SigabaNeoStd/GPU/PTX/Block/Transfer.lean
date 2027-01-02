import SigabaNeoStd.GPU.PTX.Block.Semantics

/-! # Executing a memory record

This is the executable counterpart of `Block.Transfer`. It reads every byte
of each vector element, respects element order and preserves the old value
returned by a read-modify-write. Neither missing nor leftover bytes are zero. -/

namespace PtxSym.Block.Eval

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {m m' : Mem} {ls : List Loc} {v : ℕ}

/-- Read exactly the supplied byte locations in little-endian order. -/
def read (m : Mem) : List Loc → Option ℕ
  | [] => some 0
  | l :: ls => do
    let .num b := m l | none
    if b < 256 then return b + 256 * (← read m ls) else none

theorem read_iff : read m ls = some v ↔
    v < 2^(8*ls.length) ∧ ∀ j l, ls[j]? = some l → m l = .num (bits v (8*j) 8) := by
  induction ls generalizing v with
  | nil => simp [read, eq_comm]
  | cons a ls ih =>
    have power : 2^(8*(ls.length+1)) = 256 * 2^(8*ls.length) := by
      rw [show 8*(ls.length+1) = 8+8*ls.length by omega,pow_add]
      rfl
    have next (n j : ℕ) : bits n (8*(j+1)) 8 = bits (n/256) (8*j) 8 := by
      rw [show 8*(j+1) = 8+8*j by omega,bits,pow_add,← Nat.div_div_eq_div_mul]
      rfl
    simp only [List.length_cons,power]
    constructor
    · intro h
      rw [read] at h
      cases hm : m a <;> simp only [hm,reduceCtorEq] at h
      rename_i b
      split at h <;> try contradiction
      rename_i hb
      obtain ⟨w,hw,hvw⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl : b + 256*w = v := Option.some.inj hvw
      obtain ⟨size,contents⟩ := ih.mp hw
      refine ⟨by omega,?_⟩
      rintro (_|j) l hl
      · obtain rfl : a = l := Option.some.inj hl
        rw [hm,bits]
        congr 1
        simp [Nat.add_mod,Nat.mod_eq_of_lt hb]
      · rw [next,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,Nat.zero_add]
        exact contents j l hl
    · rintro ⟨size,contents⟩
      have head : m a = .num (v%256) := by simpa [bits] using contents 0 a rfl
      have tail : read m ls = some (v/256) := by
        refine ih.mpr ⟨by omega,?_⟩
        intro j l hl
        rw [← next]
        exact contents (j+1) l hl
      simp [read,head,tail,Nat.mod_lt _ (by decide : 0 < 256),Nat.mod_add_div]

private theorem guard_eq_some {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {x : α} :
    ((guard p : Option Unit) >>= f) = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [guard,h]

/-- Update a memory image, checking the read part against that same image. -/
def access (m : Mem) : List (Ev Loc) → Option Mem
  | [] => some m
  | .acc ⟨ls,.read .weak .ret (.num v)⟩ :: tail => do
    guard (read m ls = some v)
    access m tail
  | .acc ⟨ls,.write .weak v⟩ :: tail => do
    guard ls.Nodup
    access (upd m ls v) tail
  | [.acc ⟨ls,.rmw (.strong (.acquire,.release) .gpu)
      (.atom (.alu (.add 32) v) 4) (some .ret) (.num old)⟩] => do
    guard (ls.length = 4 ∧ ls.Nodup ∧ read m ls = some old)
    return upd m ls ((old + v) % 2^32)
  | [.acc ⟨ls,.rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.max k false) v) n) (some .ret) (.num old)⟩] => do
    guard ((n = 4 ∨ n = 8) ∧ k = 8*n ∧ ls.length = n ∧ ls.Nodup ∧
      v < 2^(8*n) ∧ read m ls = some old)
    return upd m ls (max old v)
  | _ => none

set_option maxHeartbeats 1200000

theorem access_iff {es : List (Ev Loc)} :
    access m es = some m' ↔ Access m es m' := by
  constructor
  · induction es generalizing m with
    | nil =>
      rintro h
      obtain rfl : m = m' := Option.some.inj h
      exact .nil
    | cons e es ih =>
      unfold access
      split
      · contradiction
      · rename_i heq
        obtain ⟨rfl,rfl⟩ := List.cons.inj heq
        simp only [guard_eq_some]
        rintro ⟨h,t⟩
        exact .load (read_iff.mp h).1 (read_iff.mp h).2 (ih t)
      · rename_i heq
        obtain ⟨rfl,rfl⟩ := List.cons.inj heq
        simp only [guard_eq_some]
        rintro ⟨h,t⟩
        exact .store h (ih t)
      · rename_i heq
        obtain ⟨rfl,rfl⟩ := List.cons.inj heq
        simp only [guard_eq_some,Option.pure_def,Option.some.injEq]
        rintro ⟨⟨len,nd,h⟩,rfl⟩
        obtain ⟨size,contents⟩ := read_iff.mp h
        rw [len] at size
        exact .add32 len nd size contents
      · rename_i heq
        obtain ⟨rfl,rfl⟩ := List.cons.inj heq
        simp only [guard_eq_some,Option.pure_def,Option.some.injEq]
        rintro ⟨⟨width,rfl,len,nd,hv,h⟩,rfl⟩
        obtain ⟨size,contents⟩ := read_iff.mp h
        rw [len] at size
        exact .maxU width len nd size hv contents
      · simp
  · intro h
    induction h with
    | nil => rfl
    | load hv rd _ ih => simp [access,read_iff.mpr ⟨hv,rd⟩,ih]
    | store nd _ ih => simp [access,nd,ih]
    | add32 len nd hv rd =>
      have hr := read_iff.mpr ⟨by rw [len]; exact hv,rd⟩
      simp [access,len,nd,hr]
    | maxU hw len nd hv hoperand rd =>
      have hr := read_iff.mpr ⟨by rw [len]; exact hv,rd⟩
      simp [access,hw,len,nd,hoperand,hr]

def transfer (m : Mem) : StepOut Loc → Option Mem
  | ⟨[],[]⟩ | ⟨[[.exit]],[]⟩ => some m
  | ⟨[es],[]⟩ => access m es
  | ⟨[[.acc ⟨ls,.read (.strong .acquire .gpu) .ret (.num v)⟩],
        [.acc ⟨ls',.read (.strong .acquire .gpu) (.wait c) (.num v')⟩]],[]⟩ => do
    guard (ls = ls' ∧ v = v' ∧ ls.length = 4 ∧ read m ls = some v ∧ c.eval (.num v) = some true)
    return m
  | _ => none

theorem transfer_iff {r : StepOut Loc} :
    transfer m r = some m' ↔ Transfer m r m' := by
  constructor
  · unfold transfer
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact .pure
    · rintro h
      obtain rfl := Option.some.inj h
      exact .exit
    · exact fun h => .memory (access_iff.mp h)
    · simp only [guard_eq_some,Option.pure_def,Option.some.injEq]
      rintro ⟨⟨rfl,rfl,len,h,ready⟩,rfl⟩
      obtain ⟨size,contents⟩ := read_iff.mp h
      rw [len] at size
      exact .poll32 len size contents ready
    · simp
  · intro h
    cases h with
    | pure | exit => rfl
    | memory h =>
      have := access_iff.mpr h
      cases h <;> exact this
    | poll32 len hv rd ready =>
      have hr := read_iff.mpr ⟨by rw [len]; exact hv,rd⟩
      simp [transfer,len,hr,ready]

end PtxSym.Block.Eval
