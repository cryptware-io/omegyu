import Omegyu.Std.ERC.Interfaces.ERC20
import Omegyu.Std.ERC.Interfaces.Introspection
import Omegyu.Std.ERC.Interfaces.NFT
import Omegyu.Std.ERC.Interfaces.MultiToken
import Omegyu.Std.ERC.Interfaces.Operations
import Omegyu.Std.ERC.Interfaces.Account

/-! Full interfaces in the OpenZeppelin Contracts 5.7.0 ERC catalog. -/

namespace Omegyu.Std.ERC

def catalog : List Schema := [
  IERC20.schema,
  IERC20Errors.schema,
  IERC20Metadata.schema,
  IERC20Permit.schema,
  IERC2612.schema,
  IERC3009.schema,
  IERC3009Cancel.schema,
  IERC7674.schema,
  IERC4626.schema,
  IERC165.schema,
  IERC1271.schema,
  IERC1820Implementer.schema,
  IERC1820Registry.schema,
  IERC1822Proxiable.schema,
  IERC1967.schema,
  IERC5267.schema,
  IERC5313.schema,
  IERC6372.schema,
  IERC5805.schema,
  IERC7751.schema,
  IERC7913SignatureVerifier.schema,
  IERC721.schema,
  IERC721Enumerable.schema,
  IERC721Metadata.schema,
  IERC721Receiver.schema,
  IERC721Errors.schema,
  IERC2309.schema,
  IERC2981.schema,
  IERC4906.schema,
  IERC1155.schema,
  IERC1155MetadataURI.schema,
  IERC1155Receiver.schema,
  IERC1155Errors.schema,
  IERC6909.schema,
  IERC6909ContentURI.schema,
  IERC6909Metadata.schema,
  IERC6909TokenSupply.schema,
  IERC777.schema,
  IERC777Recipient.schema,
  IERC777Sender.schema,
  IERC1363.schema,
  IERC1363Receiver.schema,
  IERC1363Spender.schema,
  IERC3156FlashBorrower.schema,
  IERC3156FlashLender.schema,
  IERC7786GatewaySource.schema,
  IERC7786Recipient.schema,
  IERC7802.schema,
  IERC7579AccountConfig.schema,
  IERC7579Execution.schema,
  IERC7579Module.schema,
  IERC7579Hook.schema,
  IERC7579ModuleConfig.schema,
  IERC7579Validator.schema,
  IERC7821.schema]

end Omegyu.Std.ERC
