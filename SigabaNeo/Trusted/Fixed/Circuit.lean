import Std

/-!
# A typed language for fixed NAND circuits

A program is a finite, first-order
term for a fixed public shape. There are no Lean callbacks in the syntax.
Views are static wiring. Each node has exactly one result, which can be reused.
Bit numbering starts at the LSB.
-/

namespace SigabaNeo.Fixed

set_option autoImplicit false

structure Width where
  n : Nat
  pos : 0 < n
  deriving DecidableEq

def Width.next (w : Width) : Width := ⟨w.n + 1, Nat.succ_pos _⟩
def Width.join (a b : Width) : Width := ⟨a.n + b.n, Nat.add_pos_left a.pos _⟩
def Width.twice (w : Width) : Width := w.join w
def one : Width := ⟨1, by decide⟩

inductive Ty where
  | bit
  | bits (w : Width)
  | uint (w : Width)
  | sint (w : Width)
  deriving DecidableEq

def Ty.width : Ty → Nat
  | .bit => 1
  | .bits w | .uint w | .sint w => w.n

/-- Distinct tags remain distinct even if their widths coincide. -/
structure Val (t : Ty) where
  data : BitVec t.width
  deriving DecidableEq

namespace Val

def flag (b : Bool) : Val .bit := ⟨BitVec.ofBool b⟩
def test (b : Val .bit) : Bool := b.data.msb

@[simp] theorem test_flag (b : Bool) : (flag b).test = b := BitVec.msb_ofBool b

def unsigned (w : Width) (x : Nat) (h : x < 2 ^ w.n) : Val (.uint w) :=
  ⟨BitVec.ofNatLT x h⟩

def signed (w : Width) (z : Int) (_lo : -(2 : Int) ^ (w.n - 1) ≤ z)
    (_hi : z < (2 : Int) ^ (w.n - 1)) : Val (.sint w) :=
  ⟨BitVec.ofInt w.n z⟩

theorem signed_exact (w : Width) (z : Int) (lo hi) :
    (signed w z lo hi).data.toInt = z := BitVec.toInt_ofInt_eq_self w.pos lo hi

end Val

/-- De Bruijn references can only address inputs and prior results. -/
inductive Ref : List Ty → Ty → Type where
  | here {Γ : List Ty} {t : Ty} : Ref (t :: Γ) t
  | prev {Γ : List Ty} {t u : Ty} (r : Ref Γ t) : Ref (u :: Γ) t

inductive Bundle (F : Ty → Type) : List Ty → Type where
  | nil : Bundle F []
  | cons {t : Ty} {Γ : List Ty} (x : F t) (xs : Bundle F Γ) : Bundle F (t :: Γ)

abbrev Env := Bundle Val

def Bundle.append {F : Ty → Type} {Γ Δ : List Ty} :
    Bundle F Γ → Bundle F Δ → Bundle F (Γ ++ Δ)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

variable {Γ Δ : List Ty} {t u : Ty} {w s : Width}

def Bundle.get {F : Ty → Type} {Γ : List Ty} : Bundle F Γ → Ref Γ t → F t
  | .cons x _, .here => x
  | .cons _ xs, .prev j => xs.get j

def Bundle.map {F G : Ty → Type} {Γ : List Ty} (f : ∀ a : Ty, F a → G a) :
    Bundle F Γ → Bundle G Γ
  | .nil => .nil
  | .cons x xs => .cons (f _ x) (xs.map f)

/-- A view can only route, repeat or extend bits using public static parameters. -/
inductive View (Γ : List Ty) : Ty → Type where
  | wire {t : Ty} (r : Ref Γ t) : View Γ t
  | cast {t u : Ty} (v : View Γ t) (h : t.width = u.width) : View Γ u
  | slice {t : Ty} (v : View Γ t) (off : Nat) (len : Width)
      (bound : off + len.n ≤ t.width) : View Γ (.bits len)
  | concat {h l : Width} (hi : View Γ (.bits h)) (lo : View Γ (.bits l)) :
      View Γ (.bits (h.join l))
  | zext {w : Width} (x : View Γ (.uint w)) (v : Width) (h : w.n ≤ v.n) :
      View Γ (.uint v)
  | sext {w : Width} (x : View Γ (.sint w)) (v : Width) (h : w.n ≤ v.n) :
      View Γ (.sint v)

def View.eval (ρ : Env Γ) {t : Ty} : View Γ t → Val t
  | .wire r => ρ.get r
  | .cast v h => ⟨(v.eval ρ).data.cast h⟩
  | .slice v off len _ => ⟨(v.eval ρ).data.extractLsb' off len.n⟩
  | .concat hi lo => ⟨(hi.eval ρ).data ++ (lo.eval ρ).data⟩
  | .zext x _ h => ⟨(x.eval ρ).data.setWidth' h⟩
  | .sext x v _ => ⟨(x.eval ρ).data.signExtend v.n⟩

theorem View.slice_exact (ρ : Env Γ) (x : View Γ t) (off : Nat) (len : Width) (h) :
    ((x.slice off len h).eval ρ).data.toNat =
      (x.eval ρ).data.toNat / 2 ^ off % 2 ^ len.n := by
  change ((x.eval ρ).data.extractLsb' off len.n).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem View.concat_exact (ρ : Env Γ) (hi : View Γ (.bits w)) (lo : View Γ (.bits s)) :
    ((hi.concat lo).eval ρ).data.toNat =
      (hi.eval ρ).data.toNat * 2 ^ s.n + (lo.eval ρ).data.toNat :=
  BitVec.toNat_append_eq_mul_add _ _

theorem View.zext_exact (ρ : Env Γ) (x : View Γ (.uint w)) (v : Width) (h) :
    ((x.zext v h).eval ρ).data.toNat = (x.eval ρ).data.toNat :=
  BitVec.toNat_setWidth' h _

theorem View.sext_exact (ρ : Env Γ) (x : View Γ (.sint w)) (v : Width) (h) :
    ((x.sext v h).eval ρ).data.toInt = (x.eval ρ).data.toInt :=
  BitVec.toInt_signExtend_of_le h

inductive Gate where
  | nand
  deriving DecidableEq, Repr

/-- A compact bill of gates. Repetition is arithmetic even for very wide words.
This specifies the charge, not the wiring or a minimum over implementations. -/
inductive Schedule where
  | cells (gates : List Gate)
  | plus (a b : Schedule)
  | copies (n : Nat) (block : Schedule)

namespace Schedule

def count : Schedule → Nat
  | .cells gates => gates.length
  | .plus a b => a.count + b.count
  | .copies n a => n * a.count

def expand : Schedule → List Gate
  | .cells gates => gates
  | .plus a b => a.expand ++ b.expand
  | .copies n a => (List.replicate n a.expand).flatten

theorem count_eq (a : Schedule) : a.count = a.expand.length := by
  induction a with
  | cells => rfl
  | plus _ _ ha hb => simp only [count, expand, List.length_append, ha, hb]
  | copies n a ha =>
    simp only [count, expand, ha]
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append,
        Nat.succ_mul, ih, Nat.add_comm]

end Schedule

/-- Closed shapes of wires inside a net. Their interpretations can be
evaluated as Lean values or compiled to ordered sets of tape locations. -/
inductive WireTy where
  | bit
  | vec (width : Nat)
  | pair (left right : WireTy)
  deriving DecidableEq

abbrev WireTy.Value : WireTy → Type
  | .bit => Bool
  | .vec w => BitVec w
  | .pair a b => a.Value × b.Value

/-- Static wiring and two-input NAND. A scan threads one bit from low to high.
Both cell circuits are closed. There is no callback on a secret index. -/
inductive Net : WireTy → WireTy → Type 1 where
  | id {A : WireTy} : Net A A
  | fst {A B : WireTy} : Net (.pair A B) A
  | snd {A B : WireTy} : Net (.pair A B) B
  | pair {A B C : WireTy} (a : Net A B) (b : Net A C) : Net A (.pair B C)
  | seq {A B C : WireTy} (a : Net A B) (b : Net B C) : Net A C
  | nand : Net (.pair .bit .bit) .bit
  | lit {A : WireTy} (b : Bool) : Net A .bit
  | word : Net .bit (.vec 1)
  | cons {w : Nat} : Net (.pair .bit (.vec w)) (.vec (w+1))
  | get {w : Nat} (i : Nat) : Net (.vec w) .bit
  | resize {w : Nat} (v : Nat) : Net (.vec w) (.vec v)
  | shl {w : Nat} (k : Nat) : Net (.vec w) (.vec w)
  | scan {w : Nat} (first rest : Net (.pair .bit (.pair .bit .bit)) (.pair .bit .bit)) :
      Net (.pair (.pair (.vec w) (.vec w)) .bit) (.pair .bit (.vec w))

namespace Net

def eval {A B : WireTy} : Net A B → A.Value → B.Value
  | .id, x => x
  | .fst, x => x.1
  | .snd, x => x.2
  | .pair a b, x => (a.eval x, b.eval x)
  | .seq a b, x => b.eval (a.eval x)
  | .nand, (a,b) => !(a && b)
  | .lit b, _ => b
  | .word, b => BitVec.ofBool b
  | .cons, (b,x) => BitVec.cons b x
  | .get i, x => x.getLsbD i
  | .resize v, x => x.setWidth v
  | .shl k, x => x <<< k
  | .scan (w := w) f r, ((x,y),c) =>
    BitVec.iunfoldr (fun (i : Fin w) z =>
      (if i.val = 0 then f.eval else r.eval) (x.getLsbD i, y.getLsbD i, z)) c

def schedule {A B : WireTy} : Net A B → Schedule
  | .nand => .cells [.nand]
  | .pair a b | .seq a b => .plus a.schedule b.schedule
  | .scan (w := w) f r =>
    .plus (.copies (min 1 w) f.schedule) (.copies (w - 1) r.schedule)
  | _ => .cells []

end Net

inductive Sources (Γ : List Ty) : WireTy → Type 1 where
  | word {t : Ty} (v : View Γ t) : Sources Γ (.vec t.width)
  | bit (v : View Γ .bit) : Sources Γ .bit
  | pair {A B : WireTy} (a : Sources Γ A) (b : Sources Γ B) : Sources Γ (.pair A B)

def Sources.eval (ρ : Env Γ) {A : WireTy} : Sources Γ A → A.Value
  | .word v => (v.eval ρ).data
  | .bit v => (v.eval ρ).test
  | .pair a b => (a.eval ρ, b.eval ρ)

inductive Op (Γ : List Ty) : Ty → Type 1 where
  | const {t : Ty} (v : Val t) : Op Γ t
  | circuit {A : WireTy} {t : Ty} (inputs : Sources Γ A) (net : Net A (.vec t.width)) : Op Γ t
  | uniformBits (w : Width) : Op Γ (.bits w)

def Op.coins : Op Γ t → Nat
  | .uniformBits w => w.n
  | _ => 0

def Op.eval (ρ : Env Γ) : (o : Op Γ t) → BitVec o.coins → Val t
  | .const v, _ => v
  | .circuit a net, _ => ⟨net.eval (a.eval ρ)⟩
  | .uniformBits _, r => ⟨r⟩

def Op.schedule : Op Γ t → Schedule
  | .circuit _ net => net.schedule
  | _ => .cells []

/-- A topologically ordered DAG. A bind adds one typed wire. A return adds no node. -/
inductive Circuit : List Ty → List Ty → Type 1 where
  | ret {Γ Δ : List Ty} (ys : Bundle (View Γ) Δ) : Circuit Γ Δ
  | bind {Γ Δ : List Ty} {t : Ty} (op : Op Γ t) (rest : Circuit (t :: Γ) Δ) : Circuit Γ Δ
  | seq {Γ Δ Θ : List Ty} (a : Circuit Γ Δ) (b : Circuit Δ Θ) : Circuit Γ Θ
  | parallel {Γ Δ Θ : List Ty} (a : Circuit Γ Δ) (b : Circuit Γ Θ) : Circuit Γ (Δ ++ Θ)
  | loop {Γ : List Ty} (count : Nat) (body : Circuit Γ Γ) : Circuit Γ Γ

def Op.work (op : Op Γ t) := op.schedule.count

namespace Circuit

def work {Γ Δ : List Ty} : Circuit Γ Δ → Nat
  | .ret _ => 0
  | .bind op g => op.work + g.work
  | .seq a b | .parallel a b => a.work + b.work
  | .loop n g => n * g.work

def schedule {Γ Δ : List Ty} : Circuit Γ Δ → Schedule
  | .ret _ => .cells []
  | .bind op g => .plus op.schedule g.schedule
  | .seq a b | .parallel a b => .plus a.schedule b.schedule
  | .loop n g => .copies n g.schedule

theorem work_eq_count (g : Circuit Γ Δ) : g.work = g.schedule.count := by
  induction g <;> simp_all [work, schedule, Schedule.count, Op.work]

theorem work_exact (g : Circuit Γ Δ) : g.work = g.schedule.expand.length :=
  g.work_eq_count.trans g.schedule.count_eq

def span {Γ Δ : List Ty} : Circuit Γ Δ → Nat
  | .ret _ => 0
  | .bind op g => op.work + g.span
  | .seq a b => a.span + b.span
  | .parallel a b => max a.span b.span
  | .loop n g => n * g.span

def nodes {Γ Δ : List Ty} : Circuit Γ Δ → Nat
  | .ret _ => 0
  | .bind _ g => 1 + g.nodes
  | .seq a b | .parallel a b => a.nodes + b.nodes
  | .loop n g => n * g.nodes

/-- The first node consumes the least significant part of the tape. -/
def coins {Γ Δ : List Ty} : Circuit Γ Δ → Nat
  | .ret _ => 0
  | .bind op g => g.coins + op.coins
  | .seq a b | .parallel a b => b.coins + a.coins
  | .loop n g => n * g.coins

def run {Γ Δ : List Ty} : (g : Circuit Γ Δ) → Env Γ → BitVec g.coins → Env Δ
  | .ret ys, ρ, _ => ys.map (fun _ x ↦ x.eval ρ)
  | .bind op g, ρ, r =>
    let v := op.eval ρ (r.extractLsb' 0 op.coins)
    g.run (.cons v ρ) (r.extractLsb' op.coins g.coins)
  | .seq a b, ρ, r =>
    b.run (a.run ρ (r.extractLsb' 0 a.coins)) (r.extractLsb' a.coins b.coins)
  | .parallel a b, ρ, r =>
    (a.run ρ (r.extractLsb' 0 a.coins)).append (b.run ρ (r.extractLsb' a.coins b.coins))
  | .loop n g, ρ, r =>
    (List.range n).foldl (fun acc i ↦ g.run acc (r.extractLsb' (i * g.coins) g.coins)) ρ

theorem run_bind (op : Op Γ t) (g : Circuit (t :: Γ) Δ) (ρ : Env Γ)
    (head : BitVec op.coins) (tail : BitVec g.coins) :
    (bind op g).run ρ (tail ++ head) = g.run (.cons (op.eval ρ head) ρ) tail := by
  change g.run (.cons (op.eval ρ ((tail ++ head).extractLsb' 0 op.coins)) ρ)
    ((tail ++ head).extractLsb' op.coins g.coins) = _
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem tape_recombine (m n : Nat) (r : BitVec (m + n)) :
    r.extractLsb' n m ++ r.extractLsb' 0 n = r := BitVec.extractLsb'_append_extractLsb'

/-- A fused implementation may use any internal representation, under this contract.
Its input and output adapters must agree on the types and on the random tape order. -/
def Refines (g : Circuit Γ Δ) (kernel : Env Γ → BitVec g.coins → Env Δ) : Prop :=
  ∀ ρ r, kernel ρ r = g.run ρ r

end Circuit
end SigabaNeo.Fixed
