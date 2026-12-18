import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.ERC20.Initializable

/-! # Fixed-supply tokens with an explicit initial recipient -/

namespace Omegyu.Std.Token

def plan (info : ERC20.Metadata) : Initializable.Plan [Address, U256] where
  parts := [ERC20.issued { metadata := some info }]

def proxy (info : ERC20.Metadata) : Contract :=
  let token := Layout.For.namespaced [(Root.of ERC20.State).decl]
  ((plan info).module.deployed "TokenImpl"
    (layout := .use (Initializable.layout.append token.layout))).restrict

def certifiedProxy := certify_contract (proxy ⟨"Token", "TKN", 18⟩) [
  .method IERC20.transfer.sig (.total 47_000) ]

end Omegyu.Std.Token
