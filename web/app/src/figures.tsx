import type { ReactNode } from 'react';
import type { chapters } from './content/routes';
import { filePath } from './catalog';
import { playgroundPath } from './content/routes';
import { bytePosition, Etching, Wafer, write } from './proof-plates';
import trace from './generated/trace.json';
import vault from './generated/vault.json';
import benchmark from './generated/benchmark.json';
import { artifact } from './generated/sources.json';

type Slug = (typeof chapters)[number]['slug'];
export const actions: Record<Slug, [string, string]> = {
  '': ['Build your first contract', '/docs/first-contract/'],
  'first-contract': ['Open Counter in the playground', playgroundPath('Counter')],
  'data-types': ['Inspect a nested mapping', playgroundPath('Delegation')],
  'from-solidity': ['Open the counter', playgroundPath('Counter')],
  mappings: ['Try a grant', playgroundPath('Delegation')],
  'sum-types': ['Inspect the voting policy', playgroundPath('Quorum')],
  modifiers: ['Open the escrow', playgroundPath('Escrow')],
  'contract-laws': ['Check the getter', playgroundPath('Counter')],
  'gas-budgets': ['Inspect the measured calls', filePath('Trace.json')],
  solidity: ['Read Escrow.sol', filePath('Escrow.sol')],
  benchmarks: ['Inspect the measurements', filePath('benchmark.json')],
  deployment: ['Open the Forge script', filePath('Deploy.s.sol')],
  storage: ['Open the storage example', playgroundPath('ExplicitLayout')],
  composition: ['Open ManagedLimit', playgroundPath('ManagedLimit')],
  calls: ['Open DoubleHash', playgroundPath('DoubleHash')],
  quorum: ['Open the voting contract', playgroundPath('Quorum')],
  library: ['Generate Merkle proofs', playgroundPath('Openings')],
  groth16: ['Deploy the verifier', playgroundPath('Verifier')],
  proofs: ['Check a withdrawal proof', playgroundPath('Withdraw')],
  compiler: ['Inspect the word IR', filePath('Counter.ir.txt')],
  lifetime: ['Read the transaction theorem', '/source/?module=Omegyu.Compile.Law.Sound.History'],
  resources: ['Inspect the Counter certificate', filePath('Counter.json')],
  'linked-contracts': ['View the budget declaration', '/source/?module=Omegyu.Std.ERC.Vault'],
  execution: ['Inspect the trace', filePath('Trace.json')],
  artifacts: ['Inspect Counter.json', filePath('Counter.json')],
};

const copper = '#ff9257',
  blue = '#87d8ff',
  mint = '#78e6d3',
  gold = '#ffd08b';
const format = (n: number) => n.toLocaleString('en-US');

// The same 180-unit chip faces as the home page. Draw connections under
// the silicon and keep labels in the page plane at every viewing angle.
function Chip({
  x,
  y,
  size = 120,
  index = 1,
  color = blue,
  children,
}: {
  x: number;
  y: number;
  size?: number;
  index?: number;
  color?: string;
  children?: ReactNode;
}) {
  return (
    <g
      transform={'translate(' + x + ' ' + y + ') scale(' + size / 354 + ') translate(-196 0)'}
      color={color}
      className="layer"
    >
      <Wafer index={index}>
        {children !== undefined ? (
          <text
            x="90"
            y="94"
            textAnchor="middle"
            dominantBaseline="middle"
            fill="currentColor"
            stroke="none"
            style={{
              fontSize: typeof children === 'string' && children.length > 2 ? 58 : 94,
              fontWeight: 700,
            }}
          >
            {children}
          </text>
        ) : null}
      </Wafer>
    </g>
  );
}
function Wire({ d }: { d: string }) {
  return (
    <g>
      <path d={d} stroke="var(--rule)" strokeWidth="1.6" />
      <path
        className="pulse"
        d={d}
        stroke="var(--verm)"
        strokeWidth="2.6"
        strokeLinecap="round"
        pathLength="100"
      />
    </g>
  );
}
function Label({
  x,
  y,
  children,
  accent = false,
  left = false,
}: {
  x: number;
  y: number;
  children: ReactNode;
  accent?: boolean;
  left?: boolean;
}) {
  return (
    <text
      x={x}
      y={y}
      textAnchor={left ? 'start' : 'middle'}
      fill={accent ? 'var(--red)' : 'var(--ink)'}
    >
      {children}
    </text>
  );
}

function Stack({ names, indices }: { names: string[]; indices: number[] }) {
  const six = indices.length === 6;
  const x = 139,
    size = six ? 185 : 225;
  return (
    <>
      <path d="M139 18V237M37 69V192M241 69V192" stroke="var(--rule)" strokeDasharray="3 5" />
      {indices
        .map((index, i) => {
          const y = (six ? 52 : 63) + i * (six ? 30 : 62);
          const pin = x + size * 0.458;
          return (
            <g key={index}>
              <Chip
                x={x}
                y={y}
                size={size}
                index={index}
                color={[copper, blue, mint, gold, copper, blue][index]!}
              />
              <path
                d={'M' + pin + ' ' + y + 'H256l12 -11h13'}
                stroke="var(--rule)"
                strokeWidth="1.3"
              />
              <circle
                cx={pin}
                cy={y}
                r="3.1"
                stroke="#10191f"
                fill={[copper, blue, mint, gold, copper, blue][index]!}
              />
              <Label x={290} y={y - 6} left accent={i === 0}>
                {names[i]}
              </Label>
            </g>
          );
        })
        .toReversed()}
    </>
  );
}

function Sequence({ labels, values }: { labels: string[]; values: string[] }) {
  return (
    <>
      <Wire d="M73 150 216 78 359 150" />
      <path d="M139 108l10 3-4 9m137-17 4 9-11 2" stroke="var(--red)" strokeWidth="2" />
      {labels.map((label, i) => {
        const x = 73 + i * 143,
          y = i === 1 ? 78 : 150;
        return (
          <g key={label + values[i]}>
            <Chip x={x} y={y} size={135} color={[blue, copper, mint][i]!}>
              {values[i]}
            </Chip>
            <Label x={x} y={i === 1 ? 30 : 213} accent={i === 1}>
              {label}
            </Label>
          </g>
        );
      })}
    </>
  );
}
function Branches({ labels }: { labels: string[] }) {
  return (
    <>
      <Wire d="M83 124H157L221 60H325" />
      <Wire d="M83 124H157L221 188H325" />
      <circle cx="157" cy="124" r="4" fill="var(--verm)" />
      <Chip x={83} y={124} size={148} color={copper} index={0} />
      <Label x={83} y={185} accent>
        {labels[0]}
      </Label>
      <Chip x={325} y={60} size={136} index={1} />
      <Chip x={325} y={188} size={136} index={2} color={mint} />
      <Label x={325} y={117}>
        {labels[1]}
      </Label>
      <Label x={325} y={244}>
        {labels[2]}
      </Label>
    </>
  );
}

function VaultPayment() {
  const deposit = vault.methods.find((m) => m.method === 'deposit')!;
  return (
    <>
      <Wire d="M103 91 176 55H256L329 91" />
      <Wire d="M329 105 256 141H176L103 105" />
      <path d="m214 50 9 5-9 5m4 76-9 5 9 5" stroke="var(--red)" strokeWidth="2" />
      <Chip x={103} y={99} size={165} color={blue} index={1} />
      <Chip x={329} y={99} size={165} color={copper} index={3} />
      <Label x={103} y={34}>
        Vault
      </Label>
      <Label x={329} y={34}>
        Token
      </Label>
      <Label x={103} y={174}>
        deposit
      </Label>
      <Label x={329} y={174} accent>
        transferFrom
      </Label>
      <path d="M40 189H392" stroke="var(--rule)" strokeDasharray="2 5" />
      <Label x={216} y={221}>
        {format(deposit.local)} + {format(deposit.children)} = {format(deposit.gas)} gas
      </Label>
    </>
  );
}

function Tree({ council }: { council: boolean }) {
  return (
    <>
      <Wire d="M108 119 216 52 324 119" />
      <Wire d={council ? 'M235 192 324 119 391 192' : 'M265 192 324 119 386 192'} />
      {council ? <Wire d="M314 192 324 119" /> : <Wire d="M46 192 108 119 167 192" />}
      <Chip x={216} y={52} size={129} color={copper} index={council ? 2 : 0} />
      <Label x={300} y={43} left accent>
        {council ? '3 of 3' : 'Root'}
      </Label>
      <Chip x={108} y={119} size={105} color={council ? gold : blue} index={council ? 1 : 2} />
      <Chip x={324} y={119} size={105} color={blue} index={2} />
      {council && (
        <>
          <Label x={108} y={168}>
            Lead
          </Label>
          <Label x={108} y={189}>
            Weight 2
          </Label>
          <Label x={229} y={124}>
            2 of 3
          </Label>
        </>
      )}
      {(council ? [235, 314, 391] : [46, 167, 265, 386]).map((x, i) => (
        <g key={x}>
          <Chip x={x} y={192} size={76} color={i === 0 ? gold : mint} index={1} />
          <Label x={x} y={232}>
            {council ? ['A', 'B', 'C'][i] : 'L' + i}
          </Label>
        </g>
      ))}
    </>
  );
}
function Packing() {
  return (
    <>
      {[0, 1].map((i) => (
        <g key={i} transform={'translate(32 ' + (63 + 96 * i) + ')'}>
          <path d="M0 0l44-22h320l-44 22v28H0Z" stroke="var(--rule)" />
          {[0, 1, 2, 3].map((n) => (
            <g
              key={n}
              transform={'translate(' + n * 80 + ' 0)'}
              color={n < 2 ? blue : n === 2 ? '#9bafbe' : copper}
            >
              <path
                d="M1 0h78v28H1Z"
                fill="currentColor"
                fillOpacity={n === 2 ? 0.09 : 0.25}
                stroke="currentColor"
              />
              <path
                d="M1 0l44-22h78L79 0Z"
                fill="currentColor"
                fillOpacity={n === 2 ? 0.06 : 0.66}
                stroke="currentColor"
              />
              <path
                d="M4 14H77"
                stroke="currentColor"
                strokeWidth="15"
                strokeDasharray="1 5"
                opacity=".7"
              />
            </g>
          ))}
          <path d="M320 0l44-22V6l-44 22Z" fill="#ad522d" stroke={copper} />
          <Label x={0} y={55} left>
            {i ? 'Transient' : 'Persistent'}
          </Label>
        </g>
      ))}
      <Label x={133} y={27}>
        total
      </Label>
      <Label x={255} y={27}>
        Free
      </Label>
      <Label x={337} y={27} accent>
        count
      </Label>
      <path d="M32 92v66M352 92v66M396 69v66" stroke="var(--rule)" strokeDasharray="3 4" />
    </>
  );
}
function Chart({ stack }: { stack: boolean }) {
  const samples = stack ? trace.first.steps.map((s) => s.stack) : trace.quotes.map((q) => q.gas);
  const low = stack ? 0 : Math.min(...samples),
    high = Math.max(...samples);
  const last = samples.length - 1;
  const plot = samples.map((n, i) => [
    66 + (342 * i) / last,
    185 - (128 * (n - low)) / (high - low),
  ]);
  const store = plot[trace.first.steps.indexOf(write)]!;
  const path =
    plot
      .map(([x, y], i) =>
        !i
          ? 'M' + x + ' ' + y
          : stack
            ? 'L' + x + ' ' + y
            : samples[i] !== samples[i - 1]
              ? 'H' + x + 'V' + y
              : '',
      )
      .join('') + 'H408';
  return (
    <>
      <Label x={66} y={27} left>
        {stack ? 'Stack height (words)' : 'DoubleHash gas bound'}
      </Label>
      <path d="M66 53V185H410M66 57H410M66 121H410" stroke="var(--rule)" strokeDasharray="3 4" />
      <Label x={32} y={62}>
        {format(high)}
      </Label>
      <Label x={32} y={190}>
        {format(low)}
      </Label>
      <path d={path + 'V185H66Z'} fill="url(#signal-fill)" />
      <path
        d={path}
        stroke="var(--ocean)"
        strokeWidth="2.6"
        pathLength="100"
        className="scan-line"
      />
      <Label x={66} y={217}>
        {stack ? 1 : 0}
      </Label>
      <Label x={234} y={217}>
        {stack ? 'Instruction' : 'Input bytes'}
      </Label>
      <Label x={396} y={217}>
        {stack ? samples.length : format(last)}
      </Label>
      {stack && (
        <>
          <path
            d={'M' + store[0] + ' ' + store[1] + 'V40l-15 -15h-12'}
            stroke="var(--verm)"
            strokeWidth="1.5"
          />
          <circle r="5" cx={store[0]} cy={store[1]} fill="var(--verm)" />
          <Label x={333} y={30} accent>
            {write.op}
          </Label>
        </>
      )}
    </>
  );
}
function Builds() {
  const max = Math.max(...benchmark.results.flatMap((r) => [r.omegyu.runtime, r.solidity.runtime]));
  return (
    <>
      {['Omegyu', 'Solidity'].map((s, i) => (
        <g key={s}>
          <rect
            x={107 + i * 148}
            y={15}
            width="14"
            height="10"
            fill={i ? 'url(#hatching)' : 'var(--ocean)'}
          />
          <Label x={132 + i * 148} y={26} left>
            {s}
          </Label>
        </g>
      ))}
      {benchmark.results.map((r, i) => (
        <g key={r.name} transform={'translate(0 ' + (52 + 41 * i) + ')'}>
          <Label x={1} y={14} left>
            {r.name}
          </Label>
          {[r.omegyu, r.solidity].map((cost, k) => (
            <rect
              key={k}
              className="fill-bar"
              x="109"
              y={k * 13}
              width={(297 * cost.runtime) / max}
              height="10"
              fill={k ? 'url(#hatching)' : 'var(--ocean)'}
            />
          ))}
        </g>
      ))}
      <path d="M109 45V215H406" stroke="var(--rule)" />
      <Label x={109} y={239}>
        0
      </Label>
      <Label x={245} y={239}>
        Runtime bytes
      </Label>
      <Label x={385} y={239}>
        {format(max)}
      </Label>
    </>
  );
}
function Image() {
  const bytecode = artifact.deployedBytecode.slice(2);
  const [x, y] = bytePosition(write.pc, 170, 128, 297);
  return (
    <>
      <Chip x={170} y={128} index={4} size={297} color={copper} />
      <path
        d={'M' + x + ' ' + y + 'v50l61 57H273l31-31h77'}
        stroke="var(--ink)"
        strokeWidth="1.4"
      />
      <circle cx={x} cy={y} r="5" fill="#fff1c0" stroke="#e7651c" strokeWidth="2" />
      <Label x={339} y={174} accent>
        {write.op}
      </Label>
      <Label x={339} y={208}>
        {'0x' + write.bytes + ' @ ' + write.pc}
      </Label>
      <Label x={170} y={34}>
        {bytecode.length / 2} bytes
      </Label>
    </>
  );
}

type Scene = { description: string; scene: ReactNode };
const figures: Record<Slug, Scene> = {
  '': {
    description:
      'One Lean contract supplies the source for both the proof and the compiled bytecode.',
    scene: <Stack names={['Lean source', 'Proof', 'Bytecode']} indices={[0, 2, 4]} />,
  },
  'first-contract': {
    description: 'The first increment reads 0, adds 1, and writes 1 to storage.',
    scene: <Sequence labels={['SLOAD', 'ADD', 'SSTORE']} values={['0', '+1', '1']} />,
  },
  'data-types': {
    description: 'The expression adds two numbers. The action writes the result to storage.',
    scene: <Sequence labels={['Inputs', 'Expression', 'Write']} values={['x, y', 'x+y', 'slot']} />,
  },
  'from-solidity': {
    description: 'Solidity and Lean expose the same count and increment methods.',
    scene: <Branches labels={['Counter', 'count()', 'increment()']} />,
  },
  mappings: {
    description: 'Alice grants Bob permission until timestamp ten.',
    scene: <Sequence labels={['Principal', 'Operator', 'Expiry']} values={['A', 'B', '10']} />,
  },
  modifiers: {
    description: 'A shared lock wraps both fund and settle.',
    scene: <Branches labels={['One lock', 'fund()', 'settle()']} />,
  },
  'contract-laws': {
    description: 'The getter returns the stored value and leaves the state unchanged.',
    scene: <Sequence labels={['Value before', 'Return', 'Value after']} values={['n', 'n', 'n']} />,
  },
  'gas-budgets': {
    description: 'The first and repeat increments fit the same execution gas bound.',
    scene: (
      <Sequence
        labels={['First', 'Bound', 'Repeat']}
        values={[
          String(trace.first.gross),
          String(trace.first.bound.gas),
          String(trace.again.gross),
        ]}
      />
    ),
  },
  'sum-types': {
    description:
      'A member is a signer with an address or a committee with a council. Both carry a weight.',
    scene: <Branches labels={['Member', 'signer', 'committee']} />,
  },
  solidity: {
    description: 'If Alice settles before expiry, the escrow pays Bob.',
    scene: <Sequence labels={['Alice', 'Escrow', 'Bob']} values={['A', '100', 'B']} />,
  },
  benchmarks: {
    description: 'Runtime sizes in bytes. The table lists both implementations of each contract.',
    scene: <Builds />,
  },
  deployment: {
    description: 'The proxy keeps its address. The migration adds 41 to the stored count of 1.',
    scene: (
      <Sequence labels={['Version 1', 'Migration', 'Version 2']} values={['1', '+41', '42']} />
    ),
  },
  storage: {
    description:
      'Persistent and transient storage use the same field offsets. The first field starts at bit 0 on the right.',
    scene: <Packing />,
  },
  composition: {
    description: 'The limit getter is public. The setter requires authorization.',
    scene: <Branches labels={['ManagedLimit', 'limit()', 'setLimit()']} />,
  },
  calls: {
    description: 'DoubleHash makes two read-only calls to the SHA-256 precompile at address 2.',
    scene: <Sequence labels={['Message', 'SHA-256', 'SHA-256']} values={['in', '1', '2']} />,
  },
  quorum: {
    description:
      'The lead has weight 2. Two of the three reviewers together supply the remaining vote.',
    scene: <Tree council />,
  },
  library: {
    description: 'A four-leaf Merkle tree combines pairs of hashes to produce a root.',
    scene: <Tree council={false} />,
  },
  groth16: {
    description: 'The verifier combines the public signals and the key, then checks four pairs.',
    scene: <Sequence labels={['Signals', 'G1 MSM', 'Pairing']} values={['15, 5', 'IC', 'true']} />,
  },
  proofs: {
    description: 'A successful withdrawal of 35 from 100 leaves 65.',
    scene: <Sequence labels={['Balance', 'Withdraw', 'Remaining']} values={['100', '35', '65']} />,
  },
  compiler: {
    description:
      'The compiler proof relates Lean source to execution through the IR, optimization, assembly, and bytecode.',
    scene: (
      <Stack
        names={['Lean source', 'Word IR', 'Optimization', 'Assembly', 'Bytecode', 'Execution']}
        indices={[0, 1, 2, 3, 4, 5]}
      />
    ),
  },
  lifetime: {
    description:
      'The counter starts at 0. The first increment stores 1, and the next read returns 1.',
    scene: <Sequence labels={['Deploy', 'increment()', 'count()']} values={['0', '1', '1']} />,
  },
  resources: {
    description:
      'The certified execution gas bound for DoubleHash rises in steps as the message grows to 1,024 bytes.',
    scene: <Chart stack={false} />,
  },
  'linked-contracts': {
    description:
      'The vault calls transferFrom on its asset. The deposit bound includes both calls.',
    scene: <VaultPayment />,
  },
  execution: {
    description:
      'Stack height before each instruction of the first increment. The stack peaks at five words.',
    scene: <Chart stack />,
  },
  artifacts: {
    description:
      'Each square represents a runtime byte. The highlighted byte is the storage write during the first increment.',
    scene: <Image />,
  },
};
export function ChapterFigure({ slug }: { slug: Slug }) {
  const { description, scene } = figures[slug];
  return (
    <figure className="chapter-figure">
      <svg
        viewBox="0 0 432 256"
        fill="none"
        role="img"
        aria-label={description}
        strokeLinejoin="round"
      >
        <Etching />
        <defs>
          <mask id="grid-fade">
            <rect x="-50" y="-50" width="532" height="356" fill="url(#plot-edge)" />
          </mask>
          <linearGradient id="signal-fill" x2="0" y2="1">
            <stop stopColor="var(--ocean)" stopOpacity=".33" />
            <stop offset="1" stopColor="var(--ocean)" stopOpacity=".02" />
          </linearGradient>
          <pattern id="hatching" patternUnits="userSpaceOnUse" width="6" height="6">
            <path d="M-1 5L5 -1M1 7L7 1" stroke="var(--verm)" strokeWidth="3" />
          </pattern>
        </defs>
        <rect x="-50" y="-50" width="532" height="356" fill="url(#plot)" mask="url(#grid-fade)" />
        <path
          d="M7 15h12m-6 -6v12M413 15h12m-6 -6v12M7 241h12m-6 -6v12M413 241h12m-6 -6v12"
          stroke="var(--rule)"
        />
        {scene}
      </svg>
    </figure>
  );
}
