import StdProofs
import Sol.Main

theorem identity_returns_word :
    Sol.Main.main.identity.signature.returnTypes = [.word] := rfl
