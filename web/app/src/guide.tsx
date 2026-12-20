import { Arrow } from './arrow';
import { Link, useNavigate, useLocation } from 'react-router';
import { Fragment, useEffect, useRef, useState } from 'react';
import Missing from './missing';
import { chapters, chapterPath } from './content/routes';
import type { topic } from './content/section';
import { ChapterFigure, actions } from './figures';

type Topics = ReturnType<typeof topic>[];
type Chapter = (typeof chapters)[number];
const number = (n: number) => String(n).padStart(2, '0');
function Chapters({ chapter }: { chapter: Chapter }) {
  const list = useRef<HTMLElement>(null);
  useEffect(() => {
    const pane = list.current!;
    const current = pane.querySelector<HTMLElement>('a[href="' + chapterPath(chapter.slug) + '"]');
    if (!current) return;
    const y = current.getBoundingClientRect().top - pane.getBoundingClientRect().top;
    if (y < 0 || y + current.offsetHeight > pane.clientHeight)
      pane.scrollTop += y - pane.clientHeight / 2;
  }, [chapter]);
  return (
    <nav ref={list} aria-label="Chapters" className="chapter-list">
      {chapters.map((c, i) => (
        <Fragment key={c.slug}>
          {chapters[i - 1]?.group !== c.group && <small>{c.group}</small>}
          <Link
            prefetch="intent"
            to={chapterPath(c.slug)}
            aria-current={chapter === c ? 'page' : undefined}
          >
            <span aria-hidden="true">{number(i + 1)}</span>
            {c.title}
          </Link>
        </Fragment>
      ))}
    </nav>
  );
}

function Contents({ topics }: { topics: Topics }) {
  const [active, select] = useState(0);
  useEffect(() => {
    const headings = topics.map((t) => document.getElementById(t.id)!);
    let frame = 0;
    const update = () => {
      frame = 0;
      const top = Math.min(136, innerHeight * 0.25);
      const reachedEnd = scrollY + innerHeight >= document.documentElement.scrollHeight - 4;
      select(
        reachedEnd
          ? topics.length - 1
          : Math.max(
              0,
              headings.findLastIndex((h) => h.getBoundingClientRect().top <= top),
            ),
      );
    };
    const schedule = () => {
      if (!frame) frame = requestAnimationFrame(update);
    };
    const changes = new ResizeObserver(schedule);
    changes.observe(document.querySelector('.chapter-body')!);
    update();
    addEventListener('scroll', schedule, { passive: true });
    addEventListener('resize', schedule);
    return () => {
      changes.disconnect();
      removeEventListener('scroll', schedule);
      removeEventListener('resize', schedule);
      cancelAnimationFrame(frame);
    };
  }, [topics]);
  return (
    <nav className="contents" aria-label="On this page">
      <small>On this page</small>
      {topics.map(({ id, title }, i) => (
        <a key={id} aria-current={i === active ? 'location' : undefined} href={'#' + id}>
          {title}
        </a>
      ))}
    </nav>
  );
}

function Chapter({ chapter, index, topics }: { chapter: Chapter; index: number; topics: Topics }) {
  const { slug, title, summary } = chapter;
  const [label, url] = actions[slug];
  const next = chapters[index + 1];
  const navigate = useNavigate();
  return (
    <article>
      <div className="chapter-jump">
        <select
          aria-label="Chapters"
          value={slug}
          onChange={(e) => navigate(chapterPath(e.target.value))}
        >
          {chapters.map((c, i) => (
            <option value={c.slug} key={c.slug}>
              {number(i + 1)} / {c.title}
            </option>
          ))}
        </select>
        <select aria-label="On this page" value="" onChange={(e) => navigate('#' + e.target.value)}>
          <option value="" disabled>
            On this page
          </option>
          {topics.map(({ id, title: t }) => (
            <option value={id} key={id}>
              {t}
            </option>
          ))}
        </select>
      </div>
      <header className="chapter-lead">
        <div>
          <div className="eyebrow">
            <span>{number(index + 1)}</span>
            {chapter.group}
          </div>
          <h1>{title}</h1>
          <p className="dek">{summary}</p>
          <Link className="chapter-action" to={url}>
            {label} <Arrow />
          </Link>
        </div>
        <ChapterFigure slug={slug} />
      </header>
      <Contents topics={topics} />
      <div className="chapter-body">
        {topics.map(({ id, title: t, body }) => (
          <section key={id} aria-labelledby={id}>
            <h2 id={id} tabIndex={-1}>
              <a href={'#' + id}>{t}</a>
            </h2>
            {body}
          </section>
        ))}
        <Link
          prefetch="intent"
          className="next"
          to={next ? chapterPath(next.slug) : '/playground/'}
        >
          Next
          <span>
            {next?.title ?? 'Open playground'} <Arrow />
          </span>
        </Link>
      </div>
    </article>
  );
}
export function Guide({ pages }: { pages: Partial<Record<Chapter['slug'], Topics>> }) {
  const { pathname } = useLocation();
  const path = pathname.endsWith('/') ? pathname : pathname + '/';
  const index = chapters.findIndex((c) => chapterPath(c.slug) === path);
  const chapter = chapters[index];
  const topics = chapter && pages[chapter.slug];
  if (!chapter || !topics) return <Missing />;
  return (
    <main className="wrap docs">
      <Chapters chapter={chapter} />
      <Chapter key={chapter.slug} chapter={chapter} index={index} topics={topics} />
    </main>
  );
}
