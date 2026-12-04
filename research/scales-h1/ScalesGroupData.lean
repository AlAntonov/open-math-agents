import ScalesOrbitWords
namespace ScalesSearch.Orbit
open Fast Move
abbrev Sym := Fin 16
def wordOf (t : Sym) := moves[t.val]!
def nextSym (t : Sym) (g : Generator) : Sym := Fin.ofNat 16 (field 4 0x7be6af59c48d3f92e81db0caf35e24d17c06b72a63950841 (3*t.val+g.val))
def invSym (t : Sym) : Sym := Fin.ofNat 16 (field 4 0xfedcb9a875643210 t.val)
def relativeSym (s t : Sym) : Sym := Fin.ofNat 16 (field 4 0x12346578a9bcdef103257469b8adcfe23016475a8b9efcd32107564b9a8fedc46570123cdef8a9b57461032dcfe9b8a64752301efcda8b975643210fedcb9a88a9bcdef012346579b8adcfe10325746a8b9efcd23016475b9a8fedc32107564cdef8a9b46570123dcfe9b8a57461032efcda8b964752301fedcb9a875643210 (16*s.val+t.val))
def sourceOf (v : Nat) := field 1 0x66 v
def orientation (v t : Nat) : Sym := Fin.ofNat 16 (field 4 0xfedcba769854ba987654fe32dc103210 (4*v+t))
end ScalesSearch.Orbit
