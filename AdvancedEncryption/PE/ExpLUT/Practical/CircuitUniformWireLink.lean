import PE.ExpLUT.Practical.CircuitUniformStoreFields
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

def loop (n m k b : ℕ) (s : Probe) (q : Kernel) (d : ℕ → Addr) (r : ℕ) :
    Wired n (fun x => unfoldBook (Portable.schedule m k b s q d x) r) :=
  let a := shiftA m b
  let l := plus a (k+1)
  let h := plus l (base m)
  let p := pre a k ++ Portable.blit (k+1) (plus h m) (plus a) ++ Portable.blit m l d
  let c := fix n (Op.start.tag ++ render p r r)
  let body := many (p := fun j x =>
      render (Portable.blit m h d) r j ++
        render ((Portable.attempts m k x s).flatMap (atBase l)) r j)
    n (List.range r).reverse (fun j =>
      (fix n (render (Portable.blit m h d) r j)).cat (attempt n m k s l r j))
  let e := (fix n (render (Portable.blit m h (plus l)) r 0)).cat (tail n m k q h r 0)
  ((c.cat body).cat e).cast (by
    intro x _
    simp only [unfoldBook,Portable.schedule,render_append,a,l,h,p])

def index (n : ℕ) (s : Key) (r : ℕ) :
    Wired n (fun x => unfoldBook (s.indexedCall x r).1 (s.indexedCall x r).2) :=
  loop n s.indexed.coins s.indexed.inputs s.schedules.front s.schedules.pick s.indexed.body
    (Portable.indexAddr s.schedules.front s.schedules.gap) r

def rows (n : ℕ) (s : Key) (r : ℕ) :
    Wired n (fun x => unfoldBook (s.rowCall x r).1 (s.rowCall x r).2) :=
  if e : r = 0 then
    (block n s.none).cast (by intros; simp only [Key.rowCall,e,↓reduceIte])
  else
    (loop n s.rows.coins s.rows.inputs s.schedules.gap s.schedules.column s.rows.body
      (Portable.rowAddr s.schedules.front s.schedules.gap s.schedules.col) (r-1)).cast
      (by intros; simp only [Key.rowCall,e,↓reduceIte])

def link (p : Depth.Scan) (m t : ℕ) {c : List Bool → Call}
    (w : Wired n (fun x => unfoldBook (c x).1 (c x).2)) :
    Wired n (fun x => p.link m t (c x)) :=
  packet m (p.size t)
    ((fix n (inputBits m (p.size t))).cat
      ((fix n ((p.before m t).flatMap Bin.bits)).cat (w.drop (inputBits m p.packed).length)))

end Wired
end Wiring
end ExpLUTSaved.Uniform
