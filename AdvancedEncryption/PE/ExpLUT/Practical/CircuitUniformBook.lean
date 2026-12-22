import PE.ExpLUT.Practical.CircuitUniformPacket

/-! A finite language for scheduling gate blocks. An address is
c + b*r + a*j + d*min(j,1), with retry count r and iteration j. The
last summand skips a reserved region after candidate zero. The compiler
does not inspect the semantic inputs or any randomness. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

namespace Macro
open Assembler (unary lit truth Op)

abbrev Addr := ℕ × ℕ × ℕ × ℕ
abbrev Atom := List Bool × Addr
abbrev Code := List Atom
abbrev Book := (ℕ × ℕ × ℕ) × Code × Code × Code

def addr (x : Addr) (r j : ℕ) :=
  x.1 + x.2.1*r + x.2.2.1*j + x.2.2.2*min j 1

def atom (r j : ℕ) (x : Atom) := x.1 ++ unary (addr x.2 r j)
def render (c : Code) (r j : ℕ) := c.flatMap (atom r j)

def unfoldBook (b : Book) (r : ℕ) :=
  Op.start.tag ++ render b.2.1 r r ++
    (List.range r).reverse.flatMap (fun j => render b.2.2.1 r j) ++ render b.2.2.2 r 0

def gen (b : Book) (r : ℕ) :=
  let u := unfoldBook b r
  let M := b.1.1+b.1.2.1*r
  unary M ++ unary (width M b.1.2.2 u.length) ++ u

def plus (a : Addr) (k : ℕ) : Addr := (a.1+k,a.2)
def shiftA (c b : ℕ) : Addr := (c,b,0,0)
def op (a b : Addr) (f : Table) (d : Addr) : Code :=
  [(Op.load.tag ++ lit none,a),(Op.combine.tag ++ truth f ++ lit none,b),(Op.save.tag,d)]

def atBase (z : Addr) (x : Bin) := op (plus z x.a) (plus z x.b) x.fn (plus z x.dst)
def put (z : Addr) (x : Ref) (k : Assembler.Op) : Atom :=
  (k.tag ++ lit x.lit,plus z x.addr)

def copies {m : ℕ} (z : Addr) (d : Fin m → Addr) : Code :=
  (List.finRange m).flatMap fun i => op (d i) (d i) (Recipe.table (fun x _ => x)) (plus z i.val)

def pre (M : Addr) (n : ℕ) : Code :=
  (List.range n).map (fun i => (Op.copy.tag,plus M i)) ++ [(Op.check.tag,plus M n)]

def finish (z : Addr) (k : Kernel) : Code :=
  k.ops.flatMap (atBase z) ++ [put z k.flag .guard] ++ k.out.map (fun x => put z x .emit)

@[simp] theorem addr_plus (a : Addr) (k r j : ℕ) : addr (plus a k) r j = addr a r j+k := by
  unfold plus addr; dsimp only; omega

@[simp] theorem addr_shift (c b r j : ℕ) : addr (shiftA c b) r j = c+b*r := by
  simp [addr,shiftA]

@[simp] theorem render_append (a b : Code) (r j : ℕ) :
    render (a++b) r j = render a r j ++ render b r j := List.flatMap_append

@[simp] theorem render_op (a b : Addr) (f : Table) (d : Addr) (r j : ℕ) :
    render (op a b f d) r j =
      (Bin.mk (addr a r j) (addr b r j) f (addr d r j)).bits := by
  simp [render,op,atom,Bin.bits]

theorem render_list {α : Type} {xs : List α} {c : α → Code} {f : α → Bin} {r j : ℕ}
    (h : ∀ i, render (c i) r j = (f i).bits) :
    render (xs.flatMap c) r j = (xs.map f).flatMap Bin.bits := by
  simp only [render,List.flatMap_assoc,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => h i)

@[simp] theorem render_base (z : Addr) (xs : List Bin) (r j : ℕ) :
    render (xs.flatMap (atBase z)) r j =
      (xs.map (Bin.move (addr z r j))).flatMap Bin.bits := by
  apply render_list
  intro i
  simp [atBase,Bin.move]

@[simp] theorem render_copies {m : ℕ} (z : Addr) (d : Fin m → Addr) (r j : ℕ) :
    render (copies z d) r j =
      (blit (addr z r j) (fun i => addr (d i) r j)).flatMap Bin.bits := by
  rw [copies,blit,List.ofFn_eq_map]
  apply render_list
  intro i
  simp [copyBit]

theorem render_pre (M : Addr) (n r j : ℕ) :
    Op.start.tag ++ render (pre M n) r j = inputBits (addr M r j) n := by
  simp [render,pre,atom,inputBits,List.flatMap_map]

theorem render_finish (z : Addr) (k : Kernel) (r j : ℕ) :
    render (finish z k) r j = (k.move (addr z r j)).body := by
  rw [finish,render_append,render_append,render_base]
  simp [render,put,Kernel.move,Kernel.body,atom,Ref.bits,Ref.move,List.flatMap_map]

/-- Preprocessing uses a single test loop and a single terminal body.
No repetition count occurs in the book. -/
def book {m n : ℕ} (M b : ℕ) (p : Test m n) (k : Kernel) (d : Fin m → Addr) : Book :=
  let a := shiftA M b
  let l := plus a (n+1)
  let h := plus l (base m)
  ((M,b,n),pre a n ++ copies (plus h m) (fun i : Fin (n+1) => plus a i.val) ++ copies l d,
    copies h d ++ p.loop.flatMap (atBase l),
    copies h (fun i : Fin m => plus l i.val) ++ finish h k)

def places {m : ℕ} (d : Fin m → Addr) (r j : ℕ) : Location m := fun i => addr (d i) r j

theorem unfold_eq {m n : ℕ} (M b : ℕ) (p : Test m n) (k : Kernel) (d : Fin m → Addr) (r : ℕ) :
    unfoldBook (book M b p k d) r =
      (schedule (M+b*r) r p k (places d r)).stream (M+b*r) n := by
  let a := shiftA M b
  let l := plus a (n+1)
  let h := plus l (base m)
  have al (j : ℕ) : addr l r j = low (M+b*r) n := by simp [l,a,low,Nat.add_assoc]
  have ah (j : ℕ) : addr h r j = high (M+b*r) n m := by unfold h; rw [addr_plus,al]; rfl
  have z : render (copies h d ++ p.loop.flatMap (atBase l)) r =
      fun j => (p.round (M+b*r) (places d r j)).flatMap Bin.bits := by
    funext j
    rw [render_append,render_copies,render_base,al,ah,Test.round,List.flatMap_append]
    rfl
  unfold unfoldBook book
  dsimp only
  rw [z,render_append,render_append,←List.append_assoc,←List.append_assoc,render_pre,
    render_copies,render_copies,render_append,render_finish,render_copies]
  simp only [addr_plus,addr_shift,Kernel.stream,Kernel.body,schedule,prepare,restore,low,high,
    Test.again,←List.map_reverse,List.flatMap_map,List.flatMap_append,List.flatMap_assoc,
    List.append_assoc,Nat.add_assoc]
  rfl

theorem gen_eq {m n : ℕ} (M b : ℕ) (p : Test m n) (k : Kernel) (d : Fin m → Addr) (r : ℕ) :
    gen (book M b p k d) r =
      (schedule (M+b*r) r p k (places d r)).packet (M+b*r) n := by
  rw [gen,unfold_eq]
  rfl

end Macro
end ExpLUTSaved.Uniform.Batch
