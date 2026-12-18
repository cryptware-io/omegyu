import { useEffect, useRef, useState, type ReactNode } from 'react';
import { Arrow } from './arrow';
import { Link } from 'react-router';
import { filePath, folderPath, sourcePath } from './catalog';
import data from './generated/counter.json';
import trace from './generated/trace.json';
import { Plates, level, paint, write } from './proof-plates';

const { steps } = trace.first;
const slot = BigInt(data.artifact.storageLayout.storage[0]!.slot).toString(16).padStart(64, '0');
const addition = steps.findIndex((s) => s.op === 'ADD');
const inc = data.source
  .split('\n')
  .find((s) => s.includes('increment :='))!
  .trim();
const number = (n: number) => n.toLocaleString('en-US');

const { deployment, transaction } = data;
const layers = [
  {
    name: 'Lean source',
    heading: 'Start with a rule',
    text: 'The counter stores one number. Its increment method adds one. Its getter must return the number without changing it. You can state this rule in Lean and prove it for the installed getter.',
    detail: inc,
    file: 'Counter.lean',
    caption: 'Open the source',
    folder: 'Omegyu.Logic',
    link: 'Prove a handler law',
    guide: 'proofs/',
  },
  {
    name: 'Word IR',
    heading: 'Translate values into words',
    text: 'The compiler turns the increment into a storage read, a checked addition, and a write. A proof connects these operations in the intermediate representation (IR) to the typed field in Lean.',
    detail: 'Storage slot    0x' + slot.slice(0, 8) + '...' + slot.slice(-8),
    file: 'Counter.ir.txt',
    caption: 'Inspect the word IR',
    folder: 'Omegyu.Compile.Law.Lower',
    link: 'Follow the translation',
    guide: 'compiler/#lower-the-contract',
  },
  {
    name: 'Optimization',
    heading: 'Combine two checks',
    text: 'A call to increment must match its selector and send no ether. The optimizer combines both checks into one branch. The proof shows that the optimized code accepts exactly the same calls.',
    detail: '(selector XOR 0x' + trace.first.input + ') OR value',
    file: 'Counter.optimized.txt',
    caption: 'Inspect the optimized IR',
    folder: 'Omegyu.Ir.Law',
    link: 'Inspect the optimization passes',
    guide: 'compiler/#optimize-word-operations',
  },
  {
    name: 'Assembly',
    heading: 'Place values on the EVM stack',
    text: 'The stack must keep the old count available after addition to check for overflow. The compiler checks the emitted instructions against the optimized program. Compilation stops if that check fails.',
    detail: steps
      .slice(addition, addition + 4)
      .map((s) => s.op)
      .join('  '),
    file: 'Counter.assembly.txt',
    caption: 'Open the assembly',
    folder: 'Omegyu.Compile.Emit.Law',
    link: 'See how emission works',
    guide: 'compiler/#check-emission-and-assembly',
  },
  {
    name: 'Bytecode',
    heading: 'Encode the instructions',
    text: 'The assembler resolves labels and encodes each instruction. Omegyu checks that the EVM decodes those bytes back to the intended operations. Each square represents one byte. The highlighted byte writes to storage.',
    detail: 'Offset ' + write.pc + '    0x' + write.bytes + '    ' + write.op,
    file: 'Counter.json',
    caption: 'Inspect the artifact',
    folder: 'Omegyu.Compile.Assembly.Law',
    link: 'Read the assembly theorem',
    guide: 'compiler/#check-emission-and-assembly',
  },
  {
    name: 'Execution',
    heading: "Run bytecode on Omegyu's EVM",
    text: (
      <>
        Omegyu implements the EVM in Lean. A{' '}
        <Link to={sourcePath(transaction.module, transaction.line)}>formal proof</Link> shows that
        its receipts follow Omegyu's Prague rules for execution and gas, even if a call reverts.
      </>
    ),
    detail: 'First ' + number(trace.first.used) + '  /  Next ' + number(trace.again.used) + ' gas',
    file: 'Trace.json',
    caption: 'Stack height by step',
    folder: 'Omegyu.Compile.Law.Sound',
    link: 'Follow deployment and calls',
    guide: 'lifetime/',
  },
] as const;

function ExecutionTests() {
  return (
    <Link className="execution-tests" to="/docs/execution/#check-against-ethereum-fixtures">
      <svg width="24" height="24" viewBox="0 0 24 24" fill="none" aria-hidden="true">
        <g stroke="currentColor" strokeWidth="1.7" strokeLinecap="round" strokeLinejoin="round">
          <circle cx="12" cy="12" r="9.5" />
          <path d="M8 9h8M8 12h8M8 15h5" />
        </g>
      </svg>
      <span>
        <strong>{number(data.fixtures.total)} Prague test cases</strong>
        Ethereum execution tests {data.fixtures.release}
      </span>
      <Arrow />
    </Link>
  );
}

// Open the processor on the approach to the first chapter, then move
// between chapter centers. Reversing a scroll follows the same path.
function progress(centers: number[], y: number, start: number, end: number) {
  if (y < end) {
    const t = Math.max(0, (y - start) / (end - start));
    return t * t * (3 - 2 * t) - 1;
  }
  for (let i = 1; i < centers.length; i++) {
    if (y > centers[i]!) continue;
    const t = Math.max(0, (y - centers[i - 1]!) / (centers[i]! - centers[i - 1]!));
    return i - 1 + t * t * (3 - 2 * t);
  }
  return centers.length - 1;
}

function stickyHeight(figure: HTMLElement) {
  const stacked = matchMedia('(max-width: 745px) and (min-height: 521px)').matches;
  return stacked ? figure.offsetHeight : 0;
}

export function ProofStack({ children }: { children: ReactNode }) {
  const [selected, pick] = useState(0);
  const [hovered, highlight] = useState<number>();
  const current = layers[selected]!;
  const tour = useRef<HTMLDivElement>(null);
  const diagram = useRef<HTMLElement>(null);
  const requested = useRef<number | null>(null);

  useEffect(() => {
    const root = tour.current!;
    const figure = diagram.current!;
    const sections = Array.from(root.querySelectorAll<HTMLElement>('.proof-step'));
    const { draw, interrupt } = paint(figure);
    const motion = matchMedia('(prefers-reduced-motion: reduce)');
    let frame = 0,
      timer = 0;
    let positions: number[] = [];
    let start = 0,
      end = 0;
    let depth = -1;
    let intro = true,
      lift = 0;
    let last = 0;
    let active = 0;
    function render(time: number) {
      frame = 0;
      const target = progress(positions, scrollY, start, end);
      if (intro && (scrollY !== 0 || motion.matches || requested.current !== null)) {
        intro = false;
        lift = interrupt() ? 1 : 0;
        if (lift) last = time;
      }
      const next = requested.current ?? Math.max(0, Math.round(target));
      if (next !== active) {
        pick(next);
        active = next;
      }
      const smooth = 1 - Math.exp(-Math.min(48, time - last) / 62);
      last = time;
      depth =
        motion.matches || Math.abs(depth - target) < 0.001
          ? target
          : depth + (target - depth) * smooth;
      lift = motion.matches || lift < 0.001 ? 0 : lift * (1 - smooth);
      draw(motion.matches ? Math.round(depth) : depth, lift);
      if (depth !== target || lift) schedule();
    }
    function schedule() {
      if (!frame) frame = requestAnimationFrame(render);
    }
    function scroll() {
      schedule();
      if (requested.current !== null) {
        clearTimeout(timer);
        timer = window.setTimeout(() => {
          requested.current = null;
          schedule();
        }, 120);
      }
    }
    function measure() {
      const y = (innerHeight + stickyHeight(figure)) / 2;
      positions = sections.map((section) => {
        const r = section.getBoundingClientRect();
        return scrollY + r.top + r.height / 2 - y;
      });
      // On short phones the chip starts below the fold.
      const heroBottom = scrollY + root.firstElementChild!.getBoundingClientRect().bottom;
      start =
        innerWidth <= 745 ? Math.max(0, heroBottom + 0.75 * figure.offsetHeight - innerHeight) : 0;
      end = Math.max(start + 1, Math.min(start + 0.5 * innerHeight, 0.8 * positions[0]!));
      schedule();
    }
    const size = new ResizeObserver(measure);
    size.observe(root);
    size.observe(figure);
    measure();
    addEventListener('scroll', scroll, { passive: true });
    addEventListener('resize', measure);
    motion.addEventListener('change', schedule);
    return () => {
      removeEventListener('scroll', scroll);
      removeEventListener('resize', measure);
      motion.removeEventListener('change', schedule);
      size.disconnect();
      clearTimeout(timer);
      cancelAnimationFrame(frame);
    };
  }, []);

  function choose(i: number) {
    const section = tour.current!.querySelectorAll('.proof-step')[i]!;
    const r = section.firstElementChild!.getBoundingClientRect();
    const inset = stickyHeight(diagram.current!);
    // Center the step when it fits. Keep its heading visible on short screens.
    const top = scrollY + r.top - inset - Math.max(12, (innerHeight - inset - r.height) / 2);
    if (Math.abs(scrollY - top) < 1) return;
    requested.current = i;
    pick(i);
    window.scrollTo({
      top,
      behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth',
    });
  }
  return (
    <div className="proof-tour" ref={tour}>
      <section className="hero">
        {children}
        <div className="tour-start">
          <button className="follow-proof" onClick={() => choose(0)}>
            <Arrow direction="down" />
            Follow the proof
          </button>
          <a href="#counter">
            Jump to example <Arrow direction="down" />
          </a>
        </div>
      </section>
      <figure
        ref={diagram}
        className="proof-stack"
        aria-label="How the compiler proof fits together"
      >
        <div className="stack-map">
          <Plates selected={selected} hovered={hovered} choose={choose} highlight={highlight} />
          {layers.map(({ name }, i) => (
            <button
              type="button"
              key={name}
              aria-pressed={selected === i}
              aria-controls={'stage-' + i}
              style={{ top: 'var(--label-top, ' + ((level(i) - 18) * 100) / 500 + '%)' }}
              data-hovered={i === hovered}
              onFocus={() => highlight(i)}
              onBlur={() => highlight(undefined)}
              onClick={() => choose(i)}
              onMouseEnter={() => highlight(i)}
              onMouseLeave={() => highlight(undefined)}
            >
              <span>0{i + 1}</span>
              {name}
            </button>
          ))}
        </div>
        <figcaption>
          <span className="tour-position" aria-hidden="true">
            {layers.map(({ name }, i) => (
              <i key={name} data-active={i === selected} />
            ))}
          </span>
          <Link to={'/docs/' + current.guide}>
            {current.link} <Arrow />
          </Link>
        </figcaption>
      </figure>
      {layers.map(({ name, heading, text, folder, detail, file, caption }, i) => (
        <section key={name} id={'stage-' + i} className="proof-step" aria-label={name}>
          <div>
            <div className="eyebrow">
              <span>0{i + 1}</span>
              {name}
            </div>
            <h2>{heading}</h2>
            <p>{text}</p>
            {name === 'Execution' && <ExecutionTests />}
            <Link className="tour-example" to={filePath(file)}>
              <span>
                Counter / {caption} <Arrow />
              </span>
              <code>{detail}</code>
            </Link>
            <Link className="law-path" to={folderPath(folder)}>
              <span>Browse laws</span>
              <code>{folder}</code>
            </Link>
            {name === 'Execution' && (
              <Link className="law-path" to={sourcePath(deployment.module, deployment.line)}>
                <span>Read theorem</span>
                <code>{deployment.declaration}</code>
              </Link>
            )}
          </div>
        </section>
      ))}
    </div>
  );
}
