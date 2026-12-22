import PE.ExpLUT.Practical.CircuitUniformTemplate

/-! Relocation of constant stores. The four table entries of each
constant gate are physical reads of one public bit. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

open Batch Batch.Macro
open Assembler (Op lit truth unary)
open Portable (Block Probe Key Shape)
namespace Wired

def write (n a b d i : ℕ) :
    Wired n (fun x => (Bin.mk a b (Recipe.table fun _ _ => x.getD i false) d).bits) :=
  let v := slot n i
  let w := (v.cat v).cat (v.cat v)
  ((fix n (Op.load.tag ++ lit none ++ unary a ++ Op.combine.tag)).cat
    (w.cat (fix n (lit none ++ unary b ++ (Op.save.tag ++ unary d))))).cast (by
      intro x h; simp [Bin.bits,truth,Recipe.table,List.append_assoc])

def batch (n a z : ℕ) :
    Wired n (fun x => ((Param.load z x).map (Bin.move a)).flatMap Bin.bits) :=
  (many (p := fun i x => (Bin.move a (Param.constant (z+i) (x.getD i false))).bits)
    n (List.range n) (fun i => write n (a+0) (a+0) (a+(z+i)) i)).cast (by
      intro x e; rw [Param.load_eq,e,List.map_map,List.flatMap_map]; rfl)

def tail (n m k : ℕ) (q : Kernel) (a : Addr) (r j : ℕ) :
    Wired n (fun x => render (finish a (Param.install m k x q)) r j) :=
  ((batch n (addr a r j) (m+k+1)).cat (fix n (render (finish a q) r j))).cast (by
    intro x _
    rw [Param.finish_install,render_append,Param.seed,render_base])

def attempt (n m k : ℕ) (q : Probe) (a : Addr) (r j : ℕ) :
    Wired n (fun x => render ((Portable.attempts m k x q).flatMap (atBase a)) r j) :=
  ((batch n (addr (plus a (base m)) r j) (m+k+1)).cat
    (fix n (render ((Portable.attempts m k [] q).flatMap (atBase a)) r j))).cast (by
    intro x _
    have h : (fun i => atBase a (Bin.move (base m) i)) = atBase (plus a (base m)) := by
      funext i; simp [atBase,Bin.move,plus,Nat.add_assoc]
    have e : Portable.attempts m k x q =
        (Param.load (m+k+1) x).map (Bin.move (base m)) ++ Portable.attempts m k [] q := by
      simp [Portable.attempts,List.map_append,List.append_assoc,Param.load]
    rw [e,List.flatMap_append,render_append]
    conv_rhs => rw [List.flatMap_map,h,render_base]
    )

def block (n : ℕ) (b : Block) :
    Wired n (fun x => unfoldBook (b.call x).1 (b.call x).2) :=
  ((fix n (Op.start.tag ++ render (pre (shiftA b.coins 0) b.inputs) 0 0)).cat
    (tail n b.coins b.inputs b.body (shiftA 0 0) 0 0)).cast (by
    intro x _
    simp [Block.call,unfoldBook,once,List.append_assoc])

def direct (n : ℕ) (b : Block) :
    Wired n (fun x => codeword (b.call x)) := packet b.coins b.inputs (block n b)

end Wired
end Wiring
end ExpLUTSaved.Uniform
