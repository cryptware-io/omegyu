import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.ERC20.Initializable

/-! # Fixed-supply tokens with an explicit initial recipient -/

namespace Omegyu.Std.Token

/-- A fixed-supply token as a part: its constructor mints the supply to a
recipient. -/
def minted (info : ERC20.Metadata) : Part [Address, U256] Unit :=
  ERC20.issued { metadata := some info }

def proxy (info : ERC20.Metadata) : Contract :=
  let token := Layout.For.namespaced [(Root.of ERC20.State).decl]
  ((minted info).proxied "TokenImpl"
    (layout := .use (Initializable.layout.append token.layout))).restrict

def certifiedProxy := certify_contract (proxy ⟨"Token", "TKN", 18⟩) [
  .method IERC20.transfer.sig (.total 47_000) ]

end Omegyu.Std.Token
