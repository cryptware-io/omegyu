import { useEffect, useRef, useState, type ReactNode } from 'react';
import { Arrow } from './arrow';
import { Link } from 'react-router';
import { filePath, folderPath, sourcePath } from './catalog';
import data from './generated/counter.json';
import trace from './generated/trace.json';
import { Plates, level, paint, write } from './proof-plates';
import { pipeline } from './content/pipeline';

const { steps } = trace.first;
const slot = BigInt(data.artifact.storageLayout.storage[0]!.slot).toString(16).padStart(64, '0');
const addition = steps.findIndex((s) => s.op === 'ADD');
const getter = data.source
  .split('\n')
  .find((s) => s.includes('count :='))!
  .trim();
const number = (n: number) => n.toLocaleString('en-US');

const { deployment, transaction } = data;
const notes = {
  'Lean source': {
    heading: 'Specify what a getter returns',
    text: (
      <>
        Write your contract and its proofs in Lean. The <code>count_reads</code> theorem proves that{' '}
        <code>count()</code> returns the stored value and leaves the state unchanged for every
        caller and initial state.
      </>
    ),
    detail: getter,
    caption: 'Open the source',
    folder: 'Omegyu.Logic',
    link: 'Read the getter proof',
    guide: 'contract-laws/#state-the-rule-in-words',
  },
  'Word IR': {
    heading: 'Map fields to storage slots',
    text: (
      <>
        The compiler translates the contract into an intermediate representation (IR) that uses
        256-bit words. The storage layout determines which slot <code>count()</code> reads and{' '}
        <code>increment()</code> updates.
      </>
    ),
    detail: 'Storage slot    0x' + slot.slice(0, 8) + '...' + slot.slice(-8),
    caption: 'Inspect the word IR',
    folder: 'Omegyu.Compile.Law.Lower',
    link: 'Compile to word IR',
    guide: 'compiler/#lower-the-contract',
  },
  'Optimized IR': {
    heading: 'Optimize function dispatch',
    text: (
      <>
        The IR optimizer combines two checks into one branch. The dispatcher runs{' '}
        <code>increment()</code> only if the function selector matches and <code>msg.value</code> is
        zero.
      </>
    ),
    detail: '(uint32(msg.sig) ^ 0x' + trace.first.input + ') | msg.value',
    caption: 'Inspect the optimized IR',
    folder: 'Omegyu.Ir.Law',
    link: 'Review the IR passes',
    guide: 'compiler/#optimize-word-operations',
  },
  Assembly: {
    heading: 'Generate EVM instructions',
    text: (
      <>
        The compiler checks the assembly against the optimized IR. In <code>increment()</code>,{' '}
        <code>LT</code> compares the sum with the previous value. If the sum is smaller, the call
        reverts with <code>Panic(0x11)</code>.
      </>
    ),
    detail: steps
      .slice(addition, addition + 4)
      .map((s) => s.op)
      .join('  '),
    caption: 'Open the assembly',
    folder: 'Omegyu.Compile.Emit.Law',
    link: 'Check the generated assembly',
    guide: 'compiler/#check-emission-and-assembly',
  },
  'Optimized assembly': {
    heading: 'Optimize the assembly',
    text: (
      <>
        The compiler accepts an assembly rewrite only if it preserves behavior and does not increase
        bytecode size. In Counter, the optimizer moves <code>count()</code> after both revert paths.
        The runtime stays at {trace.emittedBytes} bytes.
      </>
    ),
    detail: `count()  RETURN offset   ${trace.emittedReturn} -> ${trace.read.steps.at(-1)!.pc}`,
    caption: 'Inspect the optimized assembly',
    folder: 'Omegyu.Compile.Assembly.Law',
    link: 'Compare assembly listings',
    guide: 'compiler/#optimize-assembly',
  },
  Bytecode: {
    heading: 'Encode runtime bytecode',
    text: (
      <>
        The assembler resolves jump targets and checks that the bytecode decodes to the optimized
        instructions. The highlighted byte is <code>SSTORE</code>, which writes the new counter
        value to storage.
      </>
    ),
    detail: 'Offset ' + write.pc + '    0x' + write.bytes + '    ' + write.op,
    caption: 'Inspect the bytecode and ABI',
    folder: 'Omegyu.Evm.Asm',
    link: 'Read the assembly theorem',
    guide: 'compiler/#encode-the-instructions',
  },
  Execution: {
    heading: 'Verify EVM execution',
    text: (
      <>
        Omegyu implements the EVM in Lean. A{' '}
        <Link to={sourcePath(transaction.module, transaction.line)}>formal proof</Link> shows that
        the interpreter executes transactions and charges gas according to Omegyu's model of
        Ethereum's Prague specification.
      </>
    ),
    detail:
      'First ' + number(trace.first.used) + ' gas  /  Next ' + number(trace.again.used) + ' gas',
    caption: 'Transaction gas for increment()',
    folder: 'Omegyu.Compile.Law.Sound',
    link: 'Follow deployment and calls',
    guide: 'lifetime/',
  },
};
const layers = pipeline.map((stage) => ({ ...stage, ...notes[stage.name] }));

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
        Official Ethereum execution tests {data.fixtures.release}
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
  // Depth -1 is the seated chip. No proof step is selected there.
  const [selected, pick] = useState(-1);
  const [hovered, highlight] = useState<number>();
  const current = layers[selected];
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
    let active = -1;
    function render(time: number) {
      frame = 0;
      const target = progress(positions, scrollY, start, end);
      if (intro && (scrollY !== 0 || motion.matches || requested.current !== null)) {
        intro = false;
        lift = interrupt() ? 1 : 0;
        if (lift) last = time;
      }
      const next = requested.current ?? Math.round(target);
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
    <div
      className="proof-tour"
      ref={tour}
      style={{ gridTemplateRows: `repeat(${layers.length + 1}, auto)` }}
    >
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
          {current && (
            <Link to={'/docs/' + current.guide}>
              {current.link} <Arrow />
            </Link>
          )}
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
